///
/// ANF normalization: surface AST (`Ast.SurfaceProgram`) -> flat AST (`Ast.Program`).
///
/// `program` transforms a program so that:
///   1. every binder (def name, parameter, let, local def) has a globally unique name
///      (alpha-renaming: binders become `<orig>%<n>`, temporaries `t%<n>`);
///      label names (`lam$<line>$<col>`, `cont$<line>$<col>`) are already unique and are
///      kept as-is -- they are not binders, so they are never freshened nor added to the env;
///   2. every `FunDecl` body is a list of statements followed by an atomic tail
///      (atomic = Int | Bool | Var | Unit | Lambda | Handler);
///   3. every let rhs is simple: atomic, or Unary/Binary/Call/IfThenElse/OpCall
///      whose immediate subexpressions are all atomic.
///
/// Effects:
///   - `EffDecl`s are passed through unchanged. Op names (`E.op`) are global symbols
///     matched by name between `OpCall` and `OpImpl`, so like lambda labels they are
///     never renamed.
///   - `OpCall` is a compound (bound to a temporary like `Call`), and it is the only
///     place where a continuation is named: `cont$<line>$<col>`, minted by `Deserialize`
///     from the call's source position exactly like `lam$<line>$<col>`. The label comes
///     through unchanged -- it is unique already and is not a binder -- and names a
///     *value*, not a body: resuming a continuation is the analysis' job, not a rewriting
///     step. A do-site outside any `run` is labelled too; nothing resumes it.
///   - `Handler` is a value (atomic, like `Lambda`) named with a fresh `handler%n`
///     (the surface handler is anonymous); each rule becomes a callable with its own
///     `rule%n` label (a counter name, like `handler%n`) and is normalized like a
///     function: its params (incl. the continuation `k`, the last one) are freshened.
///   - `run { e } with h` is sugar for thunking and has no flat counterpart: it becomes
///     `let t = h'(thunk%n)` where `thunk%n` is a fresh-labelled nullary `Lambda` whose
///     body is the ANF of `e` (the body's statements stay inside the thunk).
///
/// Surface `Let`s in nested positions (e.g. inside an if-branch or a call argument)
/// are hoisted into the enclosing statement list; this is sound for the
/// flow-insensitive analysis while the language has no effects. Surface `LocalDef`s
/// become `FunDeclStm`s (the name is bound before the body, so recursion works).
///
/// The state threaded through the recursion is a pair `(counter, env)` where
/// `env` maps original variable names to their fresh names. The counter is threaded
/// globally; the env is restored on leaving a scope (let body, local def, lambda,
/// top-level def), so binders never leak into sibling expressions. Free variables
/// (e.g. references to top-level defs) pass through unchanged.
///
pub mod Anf {

    use Ast.{Program, Fragment, FunDecl, Statement, Let, Expr, EffDecl, OpDecl, OpImpl,
             SurfaceProgram, SurfaceFrag, SurfaceFunDecl, SurfaceOpDecl, SurfaceOpImpl, SurfaceExpr}
    use Ast.Program.Program
    use Ast.FunDecl.FunDecl
    use Ast.Let.Let
    use Ast.EffDecl.EffDecl
    use Ast.OpDecl.OpDecl
    use Ast.OpImpl.OpImpl
    use Ast.SurfaceProgram.SurfaceProgram
    use Ast.SurfaceFunDecl.SurfaceFunDecl
    use Ast.SurfaceOpDecl.SurfaceOpDecl
    use Ast.SurfaceOpImpl.SurfaceOpImpl
    use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse, OpCall, Handler}
    use Ast.Cont.Cont
    use Ast.Statement.{LetStm, FunDeclStm}

    /// A normalization state: fresh-name counter and renaming environment.
    type alias St = (Int32, Map[String, String])

    /// Returns a fresh name derived from `base`, advancing the counter.
    def nextFresh(st: St, base: String): (String, St) =
        let (n, env) = st;
        (base + "%" + Int32.toString(n), (n + 1, env))

    /// Extends the renaming environment with `old -> ren`.
    def extendEnv(st: St, old: String, ren: String): St =
        let (n, env) = st;
        (n, Map.insert(old, ren, env))

    /// Leaves a scope: keeps the counter of `after`, restores the env of `before`.
    def restoreEnv(after: St, before: St): St =
        let (n, _) = after;
        let (_, env) = before;
        (n, env)

    /// Looks up the fresh name of `x`; free variables pass through unchanged.
    def lookup(env: Map[String, String], x: String): String =
        match Map.get(x, env) {
            case Some(y) => y
            case None    => x
        }

    ///
    /// Normalizes a whole program to ANF.
    ///
    pub def program(p: SurfaceProgram): Program =
        let SurfaceProgram(frags) = p;
        let st0 = registerTopLevel((0, Map.empty()), frags);
        let (out, _) = anfFrags(st0, frags);
        Program(out)

    /// Pre-registers every top-level def name with a fresh name in the env, so
    /// that references to top-level defs (which use the same plain name, e.g.
    /// ApplyDef targets) are renamed consistently with their FunDecl binder.
    /// Effect declarations bind nothing.
    def registerTopLevel(st: St, frags: List[SurfaceFrag]): St =
        match frags {
            case Nil => st
            case Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(name, _, _)) :: rest =>
                let (name1, st1) = nextFresh(st, name);
                registerTopLevel(extendEnv(st1, name, name1), rest)
            case Ast.SurfaceFrag.EffDecl(_, _) :: rest =>
                registerTopLevel(st, rest)
        }

    /// Convenience wrapper for tests: normalize a single expression.
    pub def expr(e: SurfaceExpr): (List[Statement], Expr) =
        let (stmts, t, _) = anfExpr((0, Map.empty()), e);
        (stmts, t)

    def anfFrags(st: St, frags: List[SurfaceFrag]): (List[Fragment], St) =
        match frags {
            case Nil => (Nil, st)
            case Ast.SurfaceFrag.SurfaceFunDecl(d) :: rest =>
                let (f1, st1) = anfDef(st, d);
                let (rest1, st2) = anfFrags(st1, rest);
                (f1 :: rest1, st2)
            case Ast.SurfaceFrag.EffDecl(name, ops) :: rest =>
                // declarations carry no code: passed through unchanged
                let f1 = Ast.Fragment.EffDecl(EffDecl(name, List.map(d -> { let SurfaceOpDecl(op, ps) = d; OpDecl(op, ps) }, ops)));
                let (rest1, st1) = anfFrags(st, rest);
                (f1 :: rest1, st1)
        }

    def anfDef(st: St, d: SurfaceFunDecl): (Fragment, St) =
        let SurfaceFunDecl(name, params, body) = d;
        let (_, env) = st;
        let name1 = lookup(env, name);
        let (params1, stmts1, tail1, st1) = anfFun(st, params, body);
        (Ast.Fragment.FunDecl(FunDecl(name1, params1, stmts1, tail1)), restoreEnv(st1, st))

    /// Normalizes a function: fresh param names, then the body.
    /// The returned state's env still contains the params (callers restore it).
    def anfFun(st: St, params: List[String], body: SurfaceExpr): (List[String], List[Statement], Expr, St) =
        let (params1, st1) = anfParams(st, params);
        let (stmts, tail, st2) = anfExpr(st1, body);
        (params1, stmts, tail, st2)

    /// Renames each parameter to a fresh name; the resulting env maps old -> new.
    def anfParams(st: St, params: List[String]): (List[String], St) =
        match params {
            case Nil => (Nil, st)
            case p :: ps =>
                let (p1, st1) = nextFresh(st, p);
                let (ps1, st2) = anfParams(st1, ps);
                let (n, env) = st2;
                (p1 :: ps1, (n, Map.insert(p, p1, env)))
        }

    ///
    /// Normalizes an expression to a list of statements plus an atomic tail.
    /// Compound expressions (Unary/Binary/Call/IfThenElse) are bound to a fresh temporary;
    /// surface lets and local defs are emitted as statements (hoisted to the enclosing body).
    /// The returned state carries the advanced counter and the *input* env.
    ///
    def anfExpr(st: St, e: SurfaceExpr): (List[Statement], Expr, St) =
        match e {
            case SurfaceExpr.Int(n)  => (Nil, Int(n), st)
            case SurfaceExpr.Bool(b) => (Nil, Bool(b), st)
            case SurfaceExpr.Unit    => (Nil, Unit, st)
            case SurfaceExpr.Var(x)  =>
                let (_, env) = st;
                (Nil, Var(lookup(env, x)), st)
            case SurfaceExpr.Lambda(SurfaceFunDecl(label, params, body)) =>
                // The label is already unique and is not a variable binder:
                // keep it as-is, freshen only the params/body.
                let (params1, stmts1, tail1, st1) = anfFun(st, params, body);
                (Nil, Lambda(FunDecl(label, params1, stmts1, tail1)), restoreEnv(st1, st))
            case SurfaceExpr.Let(x, e1, e2) =>
                let (s1, t1, st1) = anfExpr(st, e1);
                let (x1, st2) = nextFresh(st1, x);
                let (s2, t2, st3) = anfExpr(extendEnv(st2, x, x1), e2);
                (s1 ++ (LetStm(Let(x1, t1)) :: s2), t2, restoreEnv(st3, st))
            case SurfaceExpr.LocalDef(g, params, defBody, body) =>
                let (g1, st1) = nextFresh(st, g);
                // bound before the def body, so recursive references are renamed too
                let stG = extendEnv(st1, g, g1);
                let (params1, stmts1, tail1, st2) = anfFun(stG, params, defBody);
                let (s2, t2, st3) = anfExpr(restoreEnv(st2, stG), body);
                (FunDeclStm(FunDecl(g1, params1, stmts1, tail1)) :: s2, t2, restoreEnv(st3, st))
            case SurfaceExpr.Unary(op, e1) =>
                let (s1, t1, st1) = anfExpr(st, e1);
                let (v, st2) = nextFresh(st1, "t");
                (s1 ++ (LetStm(Let(v, Unary(op, t1))) :: Nil), Var(v), st2)
            case SurfaceExpr.Binary(e1, op, e2) =>
                let (s1, t1, st1) = anfExpr(st, e1);
                let (s2, t2, st2) = anfExpr(st1, e2);
                let (v, st3) = nextFresh(st2, "t");
                (s1 ++ s2 ++ (LetStm(Let(v, Binary(t1, op, t2))) :: Nil), Var(v), st3)
            case SurfaceExpr.Call(f, args) =>
                let (sf, tf, st1) = anfExpr(st, f);
                let (sa, ta, st2) = anfExprs(st1, args);
                let (v, st3) = nextFresh(st2, "t");
                (sf ++ sa ++ (LetStm(Let(v, Call(tf, ta))) :: Nil), Var(v), st3)
            case SurfaceExpr.OpCall(op, cont, args) =>
                // the continuation label is loc-derived and already unique (like `lam$`),
                // so it is carried through as-is and costs no counter slot
                let (sa, ta, st1) = anfExprs(st, args);
                let (v, st2) = nextFresh(st1, "t");
                (sa ++ (LetStm(Let(v, OpCall(op, cont, ta))) :: Nil), Var(v), st2)
            case SurfaceExpr.Handler(effName, impls) =>
                // a handler is a value; it gets a fresh name `handler%n` (minted before
                // its rules), and each rule is normalized like a function
                let (name, st1) = nextFresh(st, "handler");
                let (impls1, st2) = anfOpImpls(st1, impls);
                (Nil, Handler(name, effName, impls1), st2)
            case SurfaceExpr.Run(body, h) =>
                // run { body } with h  ==>  let t = h'(thunk%n), thunk%n = () -> body
                let (sh, th, st1) = anfExpr(st, h);
                let (label, st2) = nextFresh(st1, "thunk");
                let (sb, tb, st3) = anfExpr(st2, body);
                let thunk = Lambda(FunDecl(label, Nil, sb, tb));
                let (v, st4) = nextFresh(restoreEnv(st3, st1), "t");
                (sh ++ (LetStm(Let(v, Call(th, thunk :: Nil))) :: Nil), Var(v), restoreEnv(st4, st))
            case SurfaceExpr.IfThenElse(c, a, b) =>
                // branch statements are hoisted before the if (no effects yet)
                let (sc, tc, st1) = anfExpr(st, c);
                let (sa, ta, st2) = anfExpr(st1, a);
                let (sb, tb, st3) = anfExpr(st2, b);
                let (v, st4) = nextFresh(st3, "t");
                (sc ++ sa ++ sb ++ (LetStm(Let(v, IfThenElse(tc, ta, tb))) :: Nil), Var(v), st4)
        }

    /// Normalizes handler rules; each rule gets a fresh `rule%n` label (before its params)
    /// and its params (incl. the continuation, last) are fresh and scoped to that rule.
    def anfOpImpls(st: St, impls: List[SurfaceOpImpl]): (List[OpImpl], St) =
        match impls {
            case Nil => (Nil, st)
            case SurfaceOpImpl(op, params, body) :: rest =>
                let (label, stL) = nextFresh(st, "rule");
                let (params1, stmts1, tail1, st1) = anfFun(stL, params, body);
                let (rest1, st2) = anfOpImpls(restoreEnv(st1, st), rest);
                (OpImpl(label, op, params1, stmts1, tail1) :: rest1, st2)
        }

    /// Normalizes a list of expressions; every returned tail is atomic.
    def anfExprs(st: St, es: List[SurfaceExpr]): (List[Statement], List[Expr], St) =
        match es {
            case Nil => (Nil, Nil, st)
            case e :: rest =>
                let (s1, t1, st1) = anfExpr(st, e);
                let (ss, ts, st2) = anfExprs(st1, rest);
                (s1 ++ ss, t1 :: ts, st2)
        }

    ///
    /// Returns true if `e` is atomic (Int | Bool | Var | Unit | Lambda | Handler).
    ///
    pub def isAtomic(e: Expr): Bool =
        match e {
            case Int(_)    => true
            case Bool(_)   => true
            case Var(_)    => true
            case Unit      => true
            case Lambda(_) => true
            case Handler(_, _, _) => true
            case _         => false
        }

    ///
    /// Returns true if `e` is simple: atomic, or a compound whose
    /// immediate subexpressions are all atomic.
    ///
    pub def isSimple(e: Expr): Bool =
        if (isAtomic(e)) true
        else match e {
            case Unary(_, e1)         => isAtomic(e1)
            case Binary(e1, _, e2)   => isAtomic(e1) and isAtomic(e2)
            case Call(f, args)       => isAtomic(f) and List.forAll(isAtomic, args)
            case IfThenElse(c, a, b) => isAtomic(c) and isAtomic(a) and isAtomic(b)
            case OpCall(_, _, args)  => List.forAll(isAtomic, args)
            case _                    => false
        }

    ///
    /// Validator: true if the program satisfies the ANF invariants
    /// (unique binder names, simple let rhs, atomic tails).
    ///
    pub def isAnf(p: Program): Bool =
        let Program(frags) = p;
        let binders = List.foldLeft((acc, f) -> acc ++ fragBinders(f), Nil, frags);
        allDistinct(binders) and List.forAll(fragAnfOk, frags)

    def allDistinct(xs: List[String]): Bool =
        let s = List.foldLeft((acc, x) -> Set.insert(x, acc), Set.empty(), xs);
        Set.size(s) == List.length(xs)

    def fragBinders(f: Fragment): List[String] =
        match f {
            case Ast.Fragment.FunDecl(FunDecl(name, params, stmts, _)) =>
                name :: params ++ List.foldLeft((acc, st) -> acc ++ stmtBinders(st), Nil, stmts)
            case Ast.Fragment.EffDecl(_) => Nil
        }

    def stmtBinders(s: Statement): List[String] =
        match s {
            case LetStm(Let(x, _)) => x :: Nil
            case FunDeclStm(FunDecl(name, params, stmts, _)) =>
                name :: params ++ List.foldLeft((acc, st) -> acc ++ stmtBinders(st), Nil, stmts)
        }

    def fragAnfOk(f: Fragment): Bool =
        match f {
            case Ast.Fragment.FunDecl(fd) => funDeclAnfOk(fd)
            case Ast.Fragment.EffDecl(_)  => true
        }

    /// Full check of an expression: simple rhs shape, and any lambda bodies are ANF too.
    def exprAnfOk(e: Expr): Bool =
        match e {
            case Lambda(fd)          => funDeclAnfOk(fd)
            case Handler(_, _, impls) => List.forAll(opImplAnfOk, impls)
            case OpCall(_, _, args)  => List.forAll(x -> isAtomic(x) and exprAnfOk(x), args)
            case Unary(_, e1)        => isAtomic(e1) and exprAnfOk(e1)
            case Binary(e1, _, e2)   => isAtomic(e1) and exprAnfOk(e1) and isAtomic(e2) and exprAnfOk(e2)
            case Call(f, args)       => isAtomic(f) and exprAnfOk(f)
                                           and List.forAll(x -> isAtomic(x) and exprAnfOk(x), args)
            case IfThenElse(c, a, b) => isAtomic(c) and exprAnfOk(c)
                                           and isAtomic(a) and exprAnfOk(a)
                                           and isAtomic(b) and exprAnfOk(b)
            case _                    => isAtomic(e)
        }

    /// A tail must be atomic (a lambda tail must additionally have an ANF body).
    def tailAnfOk(e: Expr): Bool =
        if (not isAtomic(e)) false
        else match e {
            case Lambda(fd) => funDeclAnfOk(fd)
            case Handler(_, _, impls) => List.forAll(opImplAnfOk, impls)
            case _           => true
        }

    /// A handler rule must have an ANF body, like a function.
    def opImplAnfOk(i: OpImpl): Bool =
        let OpImpl(_, _, _, stmts, tail) = i;
        List.forAll(stmtAnfOk, stmts) and tailAnfOk(tail)

    def funDeclAnfOk(fd: FunDecl): Bool =
        let FunDecl(_, _, stmts, tail) = fd;
        List.forAll(stmtAnfOk, stmts) and tailAnfOk(tail)

    def stmtAnfOk(s: Statement): Bool =
        match s {
            case LetStm(Let(_, e)) => exprAnfOk(e)
            case FunDeclStm(fd)     => funDeclAnfOk(fd)
        }
}
