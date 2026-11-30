///
/// HMCFA -- handler m-CFA (Whiting & Germane, "HMCFA: A Precise and Practical Big-Step
/// Control Flow Analysis for Effect Handlers", ICFP 2026).
///
/// An abstract definitional interpreter over the flat ANF AST, following the paper's
/// *rebinding* rules (Fig. 17-19) with a widened global store:
///
///   - a timestamp is two components `Time(tk, tmk)`:
///       tk  -- the last `m` call-site labels (m-CFA),
///       tmk -- the last `h` delimiters, each a (delimiter label, tk at that point);
///   - environments are replaced by timestamps (m-CFA rebinding): a variable `x` in
///     scope at time `t` lives at `VAddr(x, t)`; whenever evaluation moves to a new
///     time, the free variables are copied over (`rebind`);
///   - continuations are store-allocated chains of timestamped frames, addressed by
///     the frame plus the operation invocation that captured them (`KAddr`), which
///     keeps frames of different captured continuations apart;
///   - termination comes from memoizing every relation on its input configuration
///     and iterating the whole analysis until cache and store are stable (ADI).
///
/// Program labels are the (globally unique) ANF let binders: `let t = f(a)` is the
/// call site `t`, `let t = E.op(a)` the do-site `t`, `let t = h(thunk)` the run site
/// (delimiter) `t`, `let t = k(v)` the resume site `t`.
///
/// Deviations from the paper's calculus, all forced by the Flix source language:
///   - Flix handlers have no `return` clause: handle-return is the identity;
///   - operations are n-ary; the arguments of the do-site `y` at time `t` are stored
///     at `VAddr("y#i", t)`, so `OpInfo` is (op, do-site, time);
///   - `run { e } with h` is (after ANF) the application `h(thunk)`: applying a
///     handler value installs it (eval-handler) around the thunk's body;
///   - every top-level def is an entry point; its parameters are bound to `Unknown`
///     and calling `Unknown` yields `Unknown` (values passed to it are not tracked);
///   - integers, booleans, unit and arithmetic results are a single `Base` value.
///
pub mod Hmcfa {

    use Ast.{Program, Fragment, FunDecl, Statement, Let, Expr, OpImpl}
    use Ast.Program.Program
    use Ast.FunDecl.FunDecl
    use Ast.Let.Let
    use Ast.OpImpl.OpImpl
    use Ast.Statement.{LetStm, FunDeclStm}
    use Ast.Cont.Cont
    use Ast.Expr.{Var, Lambda, Handler, OpCall, Unary, Binary, Call, IfThenElse}
    use Hmcfa.Time.Time
    use Hmcfa.VAddr.VAddr
    use Hmcfa.Den.{Clo, TopFun, HandlerV, Kont, Base, Unknown}
    use Hmcfa.Frame.{LetF, OpF, HandF}
    use Hmcfa.TFrame.TFrame
    use Hmcfa.OpInfo.OpInfo
    use Hmcfa.KAddr.{KEnd, KA}
    use Hmcfa.Value.{D, Susp}
    use Hmcfa.Config.{CBody, CCont, CApply, CHandle}

    // ── Abstract domains (Fig. 17) ──────────────────────────────────────────

    /// A meta-continuation timestamp: delimiter labels paired with the tk at the delimiter.
    pub type alias MKTime = List[(String, List[String])]

    /// `Time(tk, tmk)`: call-site component (length <= m), delimiter component (length <= h).
    pub enum Time with Eq, Order, ToString {
        case Time(List[String], MKTime)
    }

    /// A value address: variable name and the time it was bound at.
    pub enum VAddr with Eq, Order, ToString {
        case VAddr(String, Time)
    }

    /// Denotables: what an address may hold.
    pub enum Den with Eq, Order, ToString {
        // A closure: function label (lambda, local def, thunk) and its creation time.
        case Clo(String, Time)
        // A top-level def: global, so it carries no time and is never rebound.
        case TopFun(String)
        // A handler value: handler label and its creation time.
        case HandlerV(String, Time)
        // A captured continuation: handler label, handler time, delimiter label, chain.
        case Kont(String, Time, String, KAddr)
        // Any int / bool / unit value.
        case Base
        // A value from outside the program (an entry point's parameter).
        case Unknown
    }

    /// A continuation frame.
    pub enum Frame with Eq, Order, ToString {
        // `let y = [] ; rest` -- the rest is looked up by `y`; the time is the closure time.
        case LetF(String, Time)
        // The innermost frame of every continuation: the do-site itself.
        case OpF(String)
        // A handler the operation passed through: handler label, handler time, delimiter label.
        case HandF(String, Time, String)
    }

    /// A frame and the time it was pushed at.
    pub enum TFrame with Eq, Order, ToString {
        case TFrame(Frame, Time)
    }

    /// An operation invocation: op name, do-site label, do-site time.
    /// Its arguments are stored at `VAddr("<do-site>#i", time)`.
    pub enum OpInfo with Eq, Order, ToString {
        case OpInfo(String, String, Time)
    }

    /// Continuation addresses: a frame together with the invocation that captured it.
    /// The k-store maps an address to the address(es) of the next (inner) frame.
    pub enum KAddr with Eq, Order, ToString {
        case KEnd
        case KA(TFrame, OpInfo)
    }

    /// Results of evaluation: a denotable, or an operation suspended on its way out to
    /// a handler (invocation, outermost frame so far, address of the inner frames).
    pub enum Value with Eq, Order, ToString {
        case D(Den)
        case Susp(OpInfo, TFrame, KAddr)
    }

    /// Memoization keys, one per relation.
    enum Config with Eq, Order, ToString {
        case CBody(String, Time)                        // a function body at a time
        case CCont(String, Time, Value, Time)           // =>cont: frame y (closure time), value, time
        case CApply(KAddr, Den, MKTime)                 // ⇓apply
        case CHandle(String, Time, String, Value, Time) // ⇓handle
    }

    // ── Static program information ──────────────────────────────────────────

    /// Everything the interpreter looks up by label, computed once.
    type alias Prog = {
        m = Int32,
        h = Int32,
        tops = Set[String],
        // function label -> (params, statements, tail)
        funs = Map[String, (List[String], List[Statement], Expr)],
        // function label -> free variables of the body (minus params and top-level defs)
        funFvs = Map[String, List[String]],
        // let binder -> the rest of its body (statements after it, tail)
        rest = Map[String, (List[Statement], Expr)],
        // let binder -> free variables of the rest (minus the binder and top-level defs)
        restFvs = Map[String, List[String]],
        // (handler label, op) -> (params, statements, tail) of the rule
        rules = Map[(String, String), (List[String], List[Statement], Expr)],
        // (handler label, op) -> free variables of the rule body
        ruleFvs = Map[(String, String), List[String]],
        // do-site binder -> continuation label `cont$<line>$<col>`
        contOf = Map[String, String]
    }

    enum Info {
        case IFun(String, List[String], List[Statement], Expr)
        case IRest(String, List[Statement], Expr)
        case IRule(String, String, List[String], List[Statement], Expr)
        case ICont(String, String)
    }

    def infoFun(label: String, params: List[String], stmts: List[Statement], tail: Expr): List[Info] =
        Info.IFun(label, params, stmts, tail) :: infoStmts(stmts, tail)

    def infoStmts(stmts: List[Statement], tail: Expr): List[Info] =
        match stmts {
            case Nil => infoExpr(tail)
            case LetStm(Let(y, e)) :: rest =>
                let c = match e {
                    case OpCall(_, Cont(cl), _) => Info.ICont(y, cl) :: Nil
                    case _ => Nil
                };
                Info.IRest(y, rest, tail) :: c ++ infoExpr(e) ++ infoStmts(rest, tail)
            case FunDeclStm(FunDecl(g, ps, ss, t)) :: rest =>
                infoFun(g, ps, ss, t) ++ infoStmts(rest, tail)
        }

    def infoExpr(e: Expr): List[Info] =
        match e {
            case Lambda(FunDecl(l, ps, ss, t)) => infoFun(l, ps, ss, t)
            case Handler(hl, _, impls) =>
                List.flatMap(match OpImpl(_, op, ps, ss, t) ->
                    Info.IRule(hl, op, ps, ss, t) :: infoStmts(ss, t), impls)
            case OpCall(_, _, args)  => List.flatMap(infoExpr, args)
            case Unary(_, e1)        => infoExpr(e1)
            case Binary(e1, _, e2)   => infoExpr(e1) ++ infoExpr(e2)
            case Call(f, args)       => infoExpr(f) ++ List.flatMap(infoExpr, args)
            case IfThenElse(c, a, b) => infoExpr(c) ++ infoExpr(a) ++ infoExpr(b)
            case _ => Nil
        }

    // ── Free variables ──────────────────────────────────────────────────────

    def fvExpr(e: Expr): Set[String] =
        match e {
            case Var(x) => Set.singleton(x)
            case Lambda(FunDecl(_, ps, ss, t)) => fvBody(ps, ss, t)
            case Handler(_, _, impls) =>
                List.foldLeft((acc, i) -> { let OpImpl(_, _, ps, ss, t) = i; Set.union(acc, fvBody(ps, ss, t)) }, Set.empty(), impls)
            case OpCall(_, _, args)  => fvList(args)
            case Unary(_, e1)        => fvExpr(e1)
            case Binary(e1, _, e2)   => Set.union(fvExpr(e1), fvExpr(e2))
            case Call(f, args)       => Set.union(fvExpr(f), fvList(args))
            case IfThenElse(c, a, b) => Set.union(fvExpr(c), Set.union(fvExpr(a), fvExpr(b)))
            case _ => Set.empty()
        }

    def fvList(es: List[Expr]): Set[String] =
        List.foldLeft((acc, e) -> Set.union(acc, fvExpr(e)), Set.empty(), es)

    def fvBody(params: List[String], stmts: List[Statement], tail: Expr): Set[String] =
        Set.filter(x -> not List.memberOf(x, params), fvStmts(stmts, tail))

    def fvStmts(stmts: List[Statement], tail: Expr): Set[String] =
        match stmts {
            case Nil => fvExpr(tail)
            case LetStm(Let(x, e)) :: rest =>
                Set.union(fvExpr(e), Set.remove(x, fvStmts(rest, tail)))
            case FunDeclStm(FunDecl(g, ps, ss, t)) :: rest =>
                Set.remove(g, Set.union(fvBody(ps, ss, t), fvStmts(rest, tail)))
        }

    // ── Building the static information ─────────────────────────────────────

    def mkProg(m: Int32, h: Int32, p: Program): Prog =
        let Program(frags) = p;
        let tops = List.foldLeft((acc, f) -> match f {
            case Fragment.FunDecl(FunDecl(name, _, _, _)) => Set.insert(name, acc)
            case _ => acc
        }, Set.empty(), frags);
        let infos = List.flatMap(f -> match f {
            case Fragment.FunDecl(FunDecl(name, ps, ss, t)) => infoFun(name, ps, ss, t)
            case _ => Nil
        }, frags);
        let notTop = xs -> Set.toList(Set.filter(x -> not Set.memberOf(x, tops), xs));
        let funs = List.foldLeft((acc, i) -> match i {
            case Info.IFun(l, ps, ss, t) => Map.insert(l, (ps, ss, t), acc)
            case _ => acc
        }, Map.empty(), infos);
        let rest = List.foldLeft((acc, i) -> match i {
            case Info.IRest(y, ss, t) => Map.insert(y, (ss, t), acc)
            case _ => acc
        }, Map.empty(), infos);
        let rules = List.foldLeft((acc, i) -> match i {
            case Info.IRule(hl, op, ps, ss, t) => Map.insert((hl, op), (ps, ss, t), acc)
            case _ => acc
        }, Map.empty(), infos);
        let contOf = List.foldLeft((acc, i) -> match i {
            case Info.ICont(y, c) => Map.insert(y, c, acc)
            case _ => acc
        }, Map.empty(), infos);
        { m = m,
          h = h,
          tops = tops,
          funs = funs,
          funFvs = Map.map(match (ps, ss, t) -> notTop(fvBody(ps, ss, t)), funs),
          rest = rest,
          restFvs = Map.mapWithKey((y, st) -> { let (ss, t) = st; notTop(Set.remove(y, fvStmts(ss, t))) }, rest),
          rules = rules,
          ruleFvs = Map.map(match (ps, ss, t) -> notTop(fvBody(ps, ss, t)), rules),
          contOf = contOf }

    // ── Mutable analysis state ──────────────────────────────────────────────

    type alias St[r: Region] = {
        sv = Ref[Map[VAddr, Set[Den]], r],
        sk = Ref[Map[KAddr, Set[KAddr]], r],
        cin = Ref[Map[Config, Set[Value]], r],
        cout = Ref[Map[Config, Set[Value]], r],
        seen = Ref[Set[Config], r],
        dirty = Ref[Bool, r],
        callees = Ref[Set[(String, String)], r],
        unhandled = Ref[Set[String], r]
    }

    def lookupV(st: St[r], a: VAddr): Set[Den] \ r =
        Map.getWithDefault(a, Set.empty(), Ref.get(st#sv))

    def lookupK(st: St[r], a: KAddr): Set[KAddr] \ r =
        Map.getWithDefault(a, Set.empty(), Ref.get(st#sk))

    /// Joins `ds` into the value store at `a` (σ ⊔ [a ↦ ds]).
    def bindV(st: St[r], a: VAddr, ds: Set[Den]): Unit \ r =
        if (Set.isEmpty(ds)) ()
        else {
            let m = Ref.get(st#sv);
            let old = Map.getWithDefault(a, Set.empty(), m);
            let nw = Set.union(old, ds);
            if (Set.size(nw) == Set.size(old)) ()
            else {
                Ref.put(Map.insert(a, nw, m), st#sv);
                Ref.put(true, st#dirty)
            }
        }

    /// Joins `next` into the continuation store at `a`.
    def bindK(st: St[r], a: KAddr, next: KAddr): Unit \ r =
        let m = Ref.get(st#sk);
        let old = Map.getWithDefault(a, Set.empty(), m);
        if (Set.memberOf(next, old)) ()
        else {
            Ref.put(Map.insert(a, Set.insert(next, old), m), st#sk);
            Ref.put(true, st#dirty)
        }

    /// Rebinding: copies each `x` from `(x, from)` to `(x, to)`.
    def rebind(st: St[r], xs: List[String], tFrom: Time, tTo: Time): Unit \ r =
        if (tFrom == tTo) ()
        else List.forEach(x -> bindV(st, VAddr(x, tTo), lookupV(st, VAddr(x, tFrom))), xs)

    def recordCallee(st: St[r], site: String, callee: String): Unit \ r =
        Ref.put(Set.insert((site, callee), Ref.get(st#callees)), st#callees)

    ///
    /// ADI memoization: a configuration already entered in this iteration returns the
    /// previous iteration's result; otherwise it is computed and joined into `cout`.
    ///
    def memo(st: St[r], cfg: Config, compute: Unit -> Set[Value] \ r): Set[Value] \ r =
        if (Set.memberOf(cfg, Ref.get(st#seen)))
            Map.getWithDefault(cfg, Set.empty(), Ref.get(st#cin))
        else {
            Ref.put(Set.insert(cfg, Ref.get(st#seen)), st#seen);
            let prev = Map.getWithDefault(cfg, Set.empty(), Ref.get(st#cin));
            Ref.put(Map.insertWith(Set.union, cfg, prev, Ref.get(st#cout)), st#cout);
            let res = compute();
            Ref.put(Map.insertWith(Set.union, cfg, res, Ref.get(st#cout)), st#cout);
            Map.getWithDefault(cfg, Set.empty(), Ref.get(st#cout))
        }

    // ── Timestamps ──────────────────────────────────────────────────────────

    def time0(): Time = Time(Nil, Nil)

    /// ⌊l : tk⌋m
    def tick(p: Prog, l: String, tk: List[String]): List[String] = List.take(p#m, l :: tk)

    /// ⌊(l, tk) : tmk⌋h
    def push(p: Prog, l: String, tk: List[String], tmk: MKTime): MKTime = List.take(p#h, (l, tk) :: tmk)

    // ── The interpreter (Fig. 18-19) ────────────────────────────────────────

    def setD(ds: Set[Den]): Set[Value] = Set.map(D, ds)

    /// Ã: atomic expressions.
    def atom(p: Prog, st: St[r], e: Expr, t: Time): Set[Den] \ r =
        match e {
            case Var(x) =>
                if (Set.memberOf(x, p#tops)) Set.singleton(TopFun(x))
                else lookupV(st, VAddr(x, t))
            case Lambda(FunDecl(l, _, _, _)) => Set.singleton(Clo(l, t))
            case Handler(l, _, _)            => Set.singleton(HandlerV(l, t))
            case _                           => Set.singleton(Base)
        }

    /// The body of function `l` at time `t` (memoized).
    def evalBody(p: Prog, st: St[r], l: String, t: Time): Set[Value] \ r =
        memo(st, CBody(l, t), () -> match Map.get(l, p#funs) {
            case Some((_, ss, tl)) => evalSeq(p, st, ss, tl, t)
            case None              => Set.empty()
        })

    /// ⇓eval on a statement list with an atomic tail.
    def evalSeq(p: Prog, st: St[r], stmts: List[Statement], tail: Expr, t: Time): Set[Value] \ r =
        match stmts {
            case Nil => setD(atom(p, st, tail, t))
            // abs-eval-fun: the closure binds its own name at the current time
            case FunDeclStm(FunDecl(g, _, _, _)) :: rest =>
                bindV(st, VAddr(g, t), Set.singleton(Clo(g, t)));
                evalSeq(p, st, rest, tail, t)
            // absr-eval-let
            case LetStm(Let(y, ce)) :: _ =>
                Set.flatMap(v -> cont(p, st, y, t, v, t), evalc(p, st, y, ce, t))
        }

    /// ⇒cont for the frame `let y = [] ; rest` created at `tclo`, continued at `t`.
    def cont(p: Prog, st: St[r], y: String, tclo: Time, v: Value, t: Time): Set[Value] \ r =
        memo(st, CCont(y, tclo, v, t), () -> match v {
            // absr-continue-let
            case D(d) =>
                bindV(st, VAddr(y, t), Set.singleton(d));
                rebind(st, Map.getWithDefault(y, Nil, p#restFvs), tclo, t);
                match Map.get(y, p#rest) {
                    case Some((ss, tl)) => evalSeq(p, st, ss, tl, t)
                    case None           => Set.empty()
                }
            // absr-continue-op: the frame joins the captured continuation
            case Susp(o, top, next) =>
                let ak = KA(top, o);
                bindK(st, ak, next);
                Set.singleton(Susp(o, TFrame(LetF(y, tclo), t), ak))
        })

    /// ⇓evalc for the right-hand side `ce` of the let binding `y` (the label).
    def evalc(p: Prog, st: St[r], y: String, ce: Expr, t: Time): Set[Value] \ r =
        match ce {
            case Unary(_, _)         => Set.singleton(D(Base))
            case Binary(_, _, _)     => Set.singleton(D(Base))
            case IfThenElse(_, a, b) => setD(Set.union(atom(p, st, a, t), atom(p, st, b, t)))
            // absr-eval-app-op
            case OpCall(op, _, args) =>
                List.forEachWithIndex((i, a) -> bindV(st, VAddr("${y}#${i}", t), atom(p, st, a, t)), args);
                Set.singleton(Susp(OpInfo(op, y, t), TFrame(OpF(y), t), KEnd))
            case Call(f, args) =>
                Set.flatMap(d -> applyDen(p, st, y, d, args, t), atom(p, st, f, t))
            case _ => setD(atom(p, st, ce, t))
        }

    /// Applies the callee `d` at the call site `y`.
    def applyDen(p: Prog, st: St[r], y: String, d: Den, args: List[Expr], t: Time): Set[Value] \ r =
        match d {
            case Clo(l, tclo) =>
                recordCallee(st, y, l);
                callFun(p, st, y, l, tclo, args, t)
            case TopFun(l) =>
                recordCallee(st, y, l);
                callFun(p, st, y, l, time0(), args, t)
            // absr-eval-handler: applying a handler value to a thunk installs the handler
            case HandlerV(hl, th) =>
                recordCallee(st, y, hl);
                match args {
                    case a0 :: _ => Set.flatMap(thunk -> runHandler(p, st, y, hl, th, thunk, t), atom(p, st, a0, t))
                    case Nil     => Set.empty()
                }
            // absr-eval-app-kont
            case Kont(hl, th, _, ak) =>
                recordCallee(st, y, kontLabel(p, ak));
                let Time(tk, tmk) = t;
                let tk2 = tick(p, y, tk);
                let ds = match args {
                    case a :: _ => atom(p, st, a, t)
                    case Nil    => Set.singleton(Base)
                };
                Set.flatMap(dv ->
                    Set.flatMap(v -> handle(p, st, hl, th, y, v, Time(tk2, tmk)),
                        applyK(p, st, ak, dv, push(p, y, tk2, tmk))),
                    ds)
            case Unknown => Set.singleton(D(Unknown))
            case Base    => Set.empty()
        }

    /// absr-eval-app-clos
    def callFun(p: Prog, st: St[r], y: String, l: String, tclo: Time, args: List[Expr], t: Time): Set[Value] \ r =
        match Map.get(l, p#funs) {
            case None => Set.empty()
            case Some((ps, _, _)) =>
                let Time(tk, tmk) = t;
                let t2 = Time(tick(p, y, tk), tmk);
                List.forEach(match (x, a) -> bindV(st, VAddr(x, t2), atom(p, st, a, t)), List.zip(ps, args));
                rebind(st, Map.getWithDefault(l, Nil, p#funFvs), tclo, t2);
                evalBody(p, st, l, t2)
        }

    /// absr-eval-handler: the handled computation is the thunk's body, evaluated at
    /// `([], ⌊(y, tk) : tmk⌋h)`; its result is then handled at the install time `t`.
    def runHandler(p: Prog, st: St[r], y: String, hl: String, th: Time, thunk: Den, t: Time): Set[Value] \ r =
        let Time(tk, tmk) = t;
        let t2 = Time(Nil, push(p, y, tk, tmk));
        let body = match thunk {
            case Clo(l, tclo) =>
                recordCallee(st, y, l);
                rebind(st, Map.getWithDefault(l, Nil, p#funFvs), tclo, t2);
                evalBody(p, st, l, t2)
            case TopFun(l) =>
                recordCallee(st, y, l);
                evalBody(p, st, l, t2)
            case Unknown => Set.singleton(D(Unknown))
            case _ => Set.empty()
        };
        Set.flatMap(v -> handle(p, st, hl, th, y, v, t), body)

    /// ⇓handle: the handler `hl` (created at `th`, installed by delimiter `l`) receives `v` at `t`.
    def handle(p: Prog, st: St[r], hl: String, th: Time, l: String, v: Value, t: Time): Set[Value] \ r =
        memo(st, CHandle(hl, th, l, v, t), () -> match v {
            // absr-handle-return: Flix handlers have no return clause
            case D(d) => Set.singleton(D(d))
            case Susp(o, top, next) =>
                let OpInfo(op, site, ot) = o;
                // the outermost frame gets its own address, linked to the rest
                let ak = KA(top, o);
                bindK(st, ak, next);
                match Map.get((hl, op), p#rules) {
                    // absr-handle-op
                    case Some((ps, ss, tl)) =>
                        let n = List.length(ps);
                        List.forEachWithIndex((i, x) ->
                            if (i == n - 1) bindV(st, VAddr(x, t), Set.singleton(Kont(hl, th, l, ak)))
                            else bindV(st, VAddr(x, t), lookupV(st, VAddr("${site}#${i}", ot))), ps);
                        rebind(st, Map.getWithDefault((hl, op), Nil, p#ruleFvs), th, t);
                        evalSeq(p, st, ss, tl, t)
                    // absr-handle-capture-op: not ours, pass it outward
                    case None =>
                        Set.singleton(Susp(o, TFrame(HandF(hl, th, l), t), ak))
                }
        })

    /// ⇓apply: restores the continuation at `ak` with the value `d`, outermost frame last.
    def applyK(p: Prog, st: St[r], ak: KAddr, d: Den, tmk: MKTime): Set[Value] \ r =
        memo(st, CApply(ak, d, tmk), () -> match ak {
            case KEnd => Set.singleton(D(d))
            // absr-apply-continue: the do-site frame; `d` is the operation's result
            case KA(TFrame(OpF(_), _), _) => Set.singleton(D(d))
            // absr-apply-restore (rebinding is deferred to cont)
            case KA(TFrame(LetF(y, tclo), Time(ftk, _)), _) =>
                Set.flatMap(next ->
                    Set.flatMap(v -> cont(p, st, y, tclo, v, Time(ftk, tmk)), applyK(p, st, next, d, tmk)),
                    lookupK(st, ak))
            // absr-apply-restore-handle: the handler is reinstalled around the inner frames
            case KA(TFrame(HandF(hl, th, l), Time(ftk, _)), _) =>
                Set.flatMap(next ->
                    Set.flatMap(v -> handle(p, st, hl, th, l, v, Time(ftk, tmk)),
                        applyK(p, st, next, d, push(p, l, ftk, tmk))),
                    lookupK(st, ak))
        })

    /// The source-level name of a continuation: the `cont$` label of its do-site.
    def kontLabel(p: Prog, ak: KAddr): String =
        match ak {
            case KA(_, OpInfo(_, site, _)) => Map.getWithDefault(site, site, p#contOf)
            case KEnd => "kend"
        }

    // ── Driver ──────────────────────────────────────────────────────────────

    /// The result of the analysis.
    pub type alias Result = {
        // the abstract value store, (variable, time) -> denotables
        store = Map[VAddr, Set[Den]],
        // (call site, callee label): functions, handlers and continuations (`cont$` label)
        callees = Set[(String, String)],
        // operations that may escape every handler
        unhandled = Set[String],
        // do-site binder -> `cont$` label
        contOf = Map[String, String]
    }

    def entry(p: Prog, st: St[r], name: String): Unit \ r =
        let ps = match Map.get(name, p#funs) {
            case Some((ps, _, _)) => ps
            case None             => Nil
        };
        List.forEach(x -> bindV(st, VAddr(x, time0()), Set.singleton(Unknown)), ps);
        let vs = evalBody(p, st, name, time0());
        Set.forEach(v -> match v {
            case Susp(OpInfo(op, _, _), _, _) => Ref.put(Set.insert(op, Ref.get(st#unhandled)), st#unhandled)
            case _ => ()
        }, vs)

    def fixpoint(p: Prog, st: St[r], entries: List[String]): Unit \ r =
        Ref.put(Set.empty(), st#seen);
        Ref.put(Map.empty(), st#cout);
        Ref.put(false, st#dirty);
        List.forEach(entry(p, st), entries);
        let cin = Ref.get(st#cin);
        let cout = Ref.get(st#cout);
        if (cin == cout and not Ref.get(st#dirty)) ()
        else {
            Ref.put(cout, st#cin);
            fixpoint(p, st, entries)
        }

    ///
    /// Runs H(h, m): call-site sensitivity `m`, handler (delimiter) sensitivity `h`.
    /// Every top-level def is an entry point.
    ///
    pub def analyze(m: Int32, h: Int32, prog: Program): Result =
        let p = mkProg(m, h, prog);
        region rc {
            let st = {
                sv = Ref.fresh(rc, Map.empty()),
                sk = Ref.fresh(rc, Map.empty()),
                cin = Ref.fresh(rc, Map.empty()),
                cout = Ref.fresh(rc, Map.empty()),
                seen = Ref.fresh(rc, Set.empty()),
                dirty = Ref.fresh(rc, false),
                callees = Ref.fresh(rc, Set.empty()),
                unhandled = Ref.fresh(rc, Set.empty())
            };
            fixpoint(p, st, Set.toList(p#tops));
            { store = Ref.get(st#sv),
              callees = Ref.get(st#callees),
              unhandled = Ref.get(st#unhandled),
              contOf = p#contOf }
        }

    /// The source-level label of a denotable, if it has one.
    def denLabel(contOf: Map[String, String], d: Den): Option[String] =
        match d {
            case Clo(l, _)      => Some(l)
            case TopFun(l)      => Some(l)
            case HandlerV(l, _) => Some(l)
            case Kont(_, _, _, KA(_, OpInfo(_, site, _))) => Some(Map.getWithDefault(site, site, contOf))
            case _ => None
        }

    ///
    /// Forgets the timestamps: `(value label, var)` pairs, the same orientation as the
    /// 0-CFA's `PosFun` ("value ∈ [[var]]"). Base and Unknown values, and the synthetic
    /// argument addresses `<do-site>#i`, are left out.
    ///
    pub def projectResult(r: Result): Vector[(String, String)] =
        Map.foldLeftWithKey((acc, a, ds) -> {
            let VAddr(x, _) = a;
            if (String.contains(substr = "#", x)) acc
            else Set.foldLeft((acc2, d) -> match denLabel(r#contOf, d) {
                case Some(l) => Set.insert((l, x), acc2)
                case None    => acc2
            }, acc, ds)
        }, Set.empty(), r#store) |> Set.toVector

    /// H(h, m), projected: `(value label, var)` pairs.
    pub def hmcfa(m: Int32, h: Int32, prog: Program): Vector[(String, String)] =
        projectResult(analyze(m, h, prog))

    /// The context-sensitive store, one `var @ time -> labels` line per address.
    pub def showStore(r: Result): String =
        Map.foldLeftWithKey((acc, a, ds) -> {
            let VAddr(x, Time(tk, tmk)) = a;
            let vals = Set.toList(ds) |> List.map(d -> Option.getWithDefault("${d}", denLabel(r#contOf, d))) |> List.join(", ");
            acc + "${x} @ (${tk}, ${tmk}) -> {${vals}}\n"
        }, "", r#store)
}
