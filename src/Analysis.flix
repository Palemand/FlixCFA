use Fact.OpDecl
use Ast.EffDecl
use Ast.Fragment.EffDecl
use Ast.Expr.{Lambda, Var, Unary, Binary, Call, IfThenElse}
use Ast.FunDecl.FunDecl
use Ast.Program.Program
use Ast.Program

def solver(program: Ast.Program): Vector[(String, String)] =
    let rules = #{
        //fact forms
        // FunDecl(l)         -- l is a function label
        // Let(x, e)          -- let x = e, where e is a var name or lambda label
        // Call(c)            -- c is a call site (the let binder of the call)
        // Callee(c, g)       -- at call site c the callee expression is g
        // Formal(a, f, i)    -- a is the i-th formal parameter of function f
        // Actual(c, e, i)    -- e is the i-th actual argument at call site c
        // Ret(r, f)          -- r is the return expression of the callable f (a function,
        //                       lambda, handler or continuation label)
        // OpDecl(o)          -- o is the operation declared
        // OpImpl(h, o, k)    -- h is the handler label, o is the operation, k its resumption param
        // OpInvoke(c, o, ct) -- c is the do-site binder, o is the operation, ct its continuation label
        // RuleOp(r, o)       -- r is the label of a handler rule implementing operation o
        // RuleOf(r, h, o)    -- rule r belongs to handler h and implements operation o
        // InFun(c, f)        -- site c (call or do-site binder) sits directly in the body of f
        //                       (a function, lambda, thunk or rule label)
        // Passes(h, o)       -- handler h does not implement o: o passes through it
        //
        // derived:
        // RunOf(r, h)        -- r is a run site of handler h
        // Handles(f, o, h)   -- an o performed directly in f may be caught by handler h

        // PosFun(x, y) means "x ∈ [[y]]" (y points to x), consistently in all rules.

        PosFun(x, x) :- FunDecl(x). //function labels are their own value
        PosFun(y, x) :- Let(x, e), PosFun(y, e). //let-bindings: let x = e; y ∈ [[e]] implies y ∈ [[x]]

        //argument flow: the i-th actual at c flows into the i-th formal of every lambda g points to
        PosFun(o, a) :- Call(c), Callee(c, g), PosFun(f, g), Formal(a, f, i), Actual(c, e, i), PosFun(o, e).
        //return flow: the return value of every lambda g points to flows back to call site c
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(f, g), Ret(r, f), PosFun(o, r).

        PosFun(x, x) :- OpDecl(x).
        PosFun(r, op) :- RuleOp(r, op). //a rule is a value of the operation it implements

        //An operation invocation is NOT a call: the arguments are handed to the rule of a
        //handler that may catch it, but nothing is returned to the do-site -- its value comes
        //from resuming (see below).
        PosFun(o, a) :- OpInvoke(c, op, _), InFun(c, f), Handles(f, op, h), RuleOf(r, h, op), Formal(a, r, i), Actual(c, e, i), PosFun(o, e).

        //continuation: the continuation of a do-site may be the resumption parameter of
        //the rule of any handler that may catch it
        PosFun(ct, k) :- OpInvoke(c, op, ct), InFun(c, f), Handles(f, op, h), OpImpl(h, op, k).
        //   ct \subseteq k

        //a handler applies its thunk argument: the run's value is the thunk's value, which
        //the thunk's own Ret fact already describes. No syntactic shape is required, so a
        //handler bound to a let and applied through a variable works too.
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(h, g), OpImpl(h, _, _), Actual(c, lam, 0), Ret(r, lam), PosFun(o, r).

        //a run site of handler h: a call whose callee may be h
        RunOf(r, h) :- Call(r), Callee(r, g), PosFun(h, g), OpImpl(h, _, _).

        //Possible handlers. Handles(f, op, h): an op performed directly in f may be caught by
        //h, i.e. h may be the innermost handler of op around some execution of f.
        //- the thunk of a run of h runs under h ...
        Handles(th, op, h) :- RunOf(r, h), Actual(r, e, 0), PosFun(th, e), OpImpl(h, op, _).
        //- ... and the ops h does not implement pass on to the handlers of the run site
        Handles(th, op, h2) :- RunOf(r, h), Actual(r, e, 0), PosFun(th, e), Passes(h, op), InFun(r, f), Handles(f, op, h2).
        //- a callee runs in its caller's context
        Handles(g, op, h) :- Handles(f, op, h), InFun(c, f), Callee(c, x), PosFun(g, x), FunDecl(g).
        //- a rule runs outside its own handler, in the context of the handler's run site
        Handles(rl, op, h2) :- RuleOf(rl, h, _), RunOf(r, h), InFun(r, f), Handles(f, op, h2).
        //Code restored by resuming needs no rule: its frames belong to functions that already
        //have their Handles facts. Limitation: a continuation that escapes its rule and is
        //resumed elsewhere still sends the ops its handler passes on to the handlers of the
        //handler's run site only.

        //resuming a continuation runs the rest of the whole delimited computation (not only
        //the body the do-site sits in) and is handled again by the deep handler: its value
        //is the value of a run of a handler that may have captured the continuation
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(ct, g), OpInvoke(s, op, ct), InFun(s, f), Handles(f, op, h), RunOf(r, h), PosFun(o, r).
    };
    let facts = collectFactsProgram(program);
    let decls = List.foldLeft((acc, x) -> match x {case Fact.FunDecl(str) => str :: acc case _ => acc}, List.empty(), facts);
    let lets = List.foldLeft((acc, x) -> match x {case Fact.Let(str, str2) => (str, str2) :: acc case _ => acc}, List.empty(), facts);
    let calls = List.foldLeft((acc, x) -> match x {case Fact.Call(str) => str :: acc case _ => acc}, List.empty(), facts);
    let callees = List.foldLeft((acc, x) -> match x {case Fact.Callee(str, str2) => (str, str2) :: acc case _ => acc}, List.empty(), facts);
    let formals = List.foldLeft((acc, x) -> match x {case Fact.Formal(str, str2, i) => (str, str2, i) :: acc case _ => acc}, List.empty(), facts);
    let actuals = List.foldLeft((acc, x) -> match x {case Fact.Actual(str, str2, i) => (str, str2, i) :: acc case _ => acc}, List.empty(), facts);
    let rets = List.foldLeft((acc, x) -> match x {case Fact.Ret(str, str2) => (str, str2) :: acc case _ => acc}, List.empty(), facts);
    let opdecls = List.foldLeft((acc, x) -> match x {case Fact.OpDecl(name) => (name) :: acc case _ => acc}, List.empty(), facts);
    let opimpls = List.foldLeft((acc, x) -> match x {case Fact.OpImpl(hnd, name, k) => (hnd, name, k) :: acc case _ => acc}, List.empty(), facts);
    let opinvokes = List.foldLeft((acc, x) -> match x {case Fact.OpInvoke(site, name, cont) => (site, name, cont) :: acc case _ => acc}, List.empty(), facts);
    let ruleops = List.foldLeft((acc, x) -> match x {case Fact.RuleOp(rule, name) => (rule, name) :: acc case _ => acc}, List.empty(), facts);
    let ruleofs = List.foldLeft((acc, x) -> match x {case Fact.RuleOf(rule, hnd, name) => (rule, hnd, name) :: acc case _ => acc}, List.empty(), facts);
    let infuns = List.foldLeft((acc, x) -> match x {case Fact.InFun(site, f) => (site, f) :: acc case _ => acc}, List.empty(), facts);
    let passes = passesFacts(opdecls, opimpls);
    let dfacts = inject decls, lets, calls, callees, formals, actuals, rets, opdecls, opimpls, opinvokes, ruleops, ruleofs, infuns, passes
        into FunDecl/1, Let/2, Call/1, Callee/2, Formal/3, Actual/3, Ret/2, OpDecl/1, OpImpl/3, OpInvoke/3, RuleOp/2, RuleOf/3, InFun/2, Passes/2;
    let x = query rules, dfacts select (x,y) from PosFun(x,y);
    x

/// `Passes(h, op)` for every handler `h` (a label with at least one rule) and every
/// declared operation `op` that `h` does not implement. Computed here so the rules need
/// no negation.
def passesFacts(opdecls: List[String], opimpls: List[(String, String, String)]): List[(String, String)] =
    let impl = List.foldLeft((acc, x) -> { let (h, op, _) = x; Set.insert((h, op), acc) }, Set.empty(), opimpls);
    let handlers = Set.map(fst, impl);
    Set.toList(handlers) |> List.flatMap(h ->
        opdecls |> List.filter(op -> not Set.memberOf((h, op), impl)) |> List.map(op -> (h, op)))

enum Fact with Eq, Order, ToString {
    case FunDecl(String)
    case Let(String, String)
    case Call(String)
    case Callee(String, String)
    case Formal(String, String, Int32)
    case Actual(String, String, Int32)
    case Ret(String, String)

    case OpDecl(String)
    case OpImpl(String, String, String) //handler label, operation, resumption parameter
    case OpInvoke(String, String, String) //do-site binder, operation, continuation label
    case RuleOp(String, String) //rule label, operation
    case RuleOf(String, String, String) //rule label, handler label, operation
    case InFun(String, String) //site (call or do-site binder), enclosing function/rule label
}

/// Collects facts from inside an expression: nested lambdas and handlers contribute
/// their own FunDecl facts (recursively), so one buried in a call argument or a
/// branch is not lost. Call sites and do-sites themselves are collected in
/// collectFactsStm, where the let binder gives the site its unique name.
///
/// A continuation's return is not visible from an expression: it is the tail of the
/// body the do-site sits in. That tail is therefore known only to the walkers that own
/// a body (`collectFactsFDecl`, `collectFactsOpImpl`) and is never threaded through here.
///
def collectFactsExpr(expr: Ast.Expr): List[Fact] =
    match expr {
        case Lambda(fd)          => collectFactsFDecl(fd)
        case Unary(_, e)         => collectFactsExpr(e)
        case Binary(e1, _, e2)   => collectFactsExpr(e1) ++ collectFactsExpr(e2)
        case Call(f, args)       => collectFactsExpr(f) ++ List.flatMap(collectFactsExpr, args)
        case IfThenElse(c, a, b) => collectFactsExpr(c) ++ collectFactsExpr(a) ++ collectFactsExpr(b)
        case Ast.Expr.OpCall(_op, _cont, args) => List.flatMap(collectFactsExpr, args)
        case Ast.Expr.Handler(hName, _effName, opimpls) =>
            Fact.FunDecl(hName) :: List.flatMap(collectFactsOpImpl(hName), opimpls)
        case _                    => Nil
    }

/// A handler rule, named after the handler that declares it plus the operation it
/// implements (`handler%3.MyEff.inc`): the operation name is qualified, so the label
/// carries handler, effect and operation at once. Its parameters receive the invocation's
/// arguments and its value is the value of the `run` that installed the handler -- which is
/// why the abortive `Ret` below names the handler and not the rule: nothing calls a rule by
/// label. The rule's own tail is what a continuation created in its body resumes to.
/// The `label` that `Anf` mints (`rule%n`) is deliberately unused for now.
def collectFactsOpImpl(handlerLabel: String, impl: Ast.OpImpl): List[Fact] = 
    let Ast.OpImpl.OpImpl(_label, name, params, stms, ret) = impl;
    let rule = handlerLabel + "." + name;
    let k = List.last(params) |> Option.getWithDefault("");
    let pfacts = params |> List.mapWithIndex((i, p) -> Fact.Formal(p, rule, i));
    Fact.RuleOp(rule, name)
    :: Fact.RuleOf(rule, handlerLabel, name)
    :: Fact.FunDecl(rule)
    :: Fact.OpImpl(handlerLabel, name, k)
    // the abortive case: if the rule does not resume, its value IS the value of the run
    :: Fact.Ret(Ast.exprToString(ret), handlerLabel)
    :: collectFactsExpr(ret)
    ++ List.flatMap(collectFactsStm(rule, ret), stms)
    ++ pfacts

/// `fn` is the label of the function, lambda, thunk or rule whose body this statement is in
/// (sites record it in `InFun`). `tail` is the tail of that body (a function's return, a
/// rule's tail, a thunk's tail): resuming a continuation created here yields that value.
def collectFactsStm(fn: String, tail: Ast.Expr, stm: Ast.Statement): List[Fact] =
    match stm {
        // let c = g(a1, ..., an);  -- the binder c is the call site
        case Ast.Statement.LetStm(Ast.Let.Let(c, Call(f, args))) =>
            Fact.Call(c)
            :: Fact.InFun(c, fn)
            :: Fact.Callee(c, Ast.exprToString(f))
            :: List.mapWithIndex((i, a) -> Fact.Actual(c, Ast.exprToString(a), i), args)
            ++ collectFactsExpr(Call(f, args))
        // let x = if c then a else b;  -- post-ANF the branches are atomic
        case Ast.Statement.LetStm(Ast.Let.Let(x, IfThenElse(c, a, b))) =>
            Fact.Let(x, Ast.exprToString(a))
            :: Fact.Let(x, Ast.exprToString(b))
            :: collectFactsExpr(IfThenElse(c, a, b))
        // let x = E.op(a1, ..., an);  -- a do-site
        case Ast.Statement.LetStm(Ast.Let.Let(x, Ast.Expr.OpCall(opName, Ast.Cont.Cont(cont), args))) => 
            Fact.OpInvoke(x, opName, cont)
            :: Fact.InFun(x, fn)
            :: Fact.FunDecl(cont)
            // resuming the continuation puts the resumed value in the do-site binder ...
            :: Fact.Formal(x, cont, 0)
            // ... and yields the value of the enclosing body
            :: Fact.Ret(Ast.exprToString(tail), cont)
            :: List.mapWithIndex((i, a) -> Fact.Actual(x, Ast.exprToString(a), i), args)
            ++ List.flatMap(collectFactsExpr, args)
        case Ast.Statement.LetStm(Ast.Let.Let(x, e)) =>
            let head = match e {
                case Var(_)     => Fact.Let(x, Ast.exprToString(e)) :: Nil
                case Lambda(_) => Fact.Let(x, Ast.exprToString(e)) :: Nil
                // a handler is a value too: `let h = handler ...; h(thunk)` is a run site
                // whose callee is a variable
                case Ast.Expr.Handler(_, _, _) => Fact.Let(x, Ast.exprToString(e)) :: Nil
                case _           => Nil
            };
            head ++ collectFactsExpr(e)
        case Ast.Statement.FunDeclStm(fdecl) => collectFactsFDecl(fdecl)
    }

def collectFactsFDecl(fdecl: Ast.FunDecl): List[Fact] =
    let Ast.FunDecl.FunDecl(funname, params, stms, ret) = fdecl;
    let pfacts = params |> List.mapWithIndex((i, p) -> Fact.Formal(p, funname, i));
    Fact.Ret(Ast.exprToString(ret), funname) 
        :: Fact.FunDecl(funname) 
        :: (List.flatMap(collectFactsStm(funname, ret), stms) 
        ++ collectFactsExpr(ret)) 
        ++ pfacts

def collectFactsFragment(fragment: Ast.Fragment): List[Fact] =
    match fragment {
        case Ast.Fragment.FunDecl(fdecl) => collectFactsFDecl(fdecl)
        case Ast.Fragment.EffDecl(edecl) => collectFactsEffDecl(edecl)
    }

def collectFactsEffDecl(decl: EffDecl): List[Fact] = 
    let EffDecl.EffDecl(_name, ops) = decl;
    ops |> List.map(match Ast.OpDecl.OpDecl(name, _) -> Fact.OpDecl(name))

//recursive decent
def collectFactsProgram(program: Program): List[Fact] = 
    let Program(lst) = program;
    let x = List.flatMap(collectFactsFragment, lst);
    x

def printFacts(facts: List[Fact]): Unit \ IO =
    println("Fdecls\n");
    List.forEach(println, facts)
