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

        // PosFun(x, y) means "x ∈ [[y]]" (y points to x), consistently in all rules.

        PosFun(x, x) :- FunDecl(x). //function labels are their own value
        PosFun(y, x) :- Let(x, e), PosFun(y, e). //let-bindings: let x = e; y ∈ [[e]] implies y ∈ [[x]]

        //argument flow: the i-th actual at c flows into the i-th formal of every lambda g points to
        PosFun(o, a) :- Call(c), Callee(c, g), PosFun(f, g), Formal(a, f, i), Actual(c, e, i), PosFun(o, e).
        //return flow: the return value of every lambda g points to flows back to call site c
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(f, g), Ret(r, f), PosFun(o, r).

        PosFun(x, x) :- OpDecl(x).
        PosFun(r, op) :- RuleOp(r, op). //a rule is a value of the operation it implements

        //An operation invocation is NOT a call: the arguments are handed to the rule, but
        //nothing is returned to the do-site -- its value comes from resuming (see below).
        PosFun(o, a) :- OpInvoke(c, op, ct), RuleOp(r, op), Formal(a, r, i), Actual(c, e, i), PosFun(o, e).

        //continuation: the continuation of a do-site may be the resumption parameter of
        //any rule of the same operation (pooled: no context)
        PosFun(ct, k) :- OpInvoke(c, op, ct), OpImpl(h, op, k).
        //   ct \subseteq k

        //a handler applies its thunk argument: the run's value is the thunk's value, which
        //the thunk's own Ret fact already describes. No syntactic shape is required, so a
        //handler bound to a let and applied through a variable works too.
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(h, g), OpImpl(h, _, _), Actual(c, lam, 0), Ret(r, lam), PosFun(o, r).

        //a run site of handler h: a call whose callee may be h
        RunOf(r, h) :- Call(r), Callee(r, g), PosFun(h, g), OpImpl(h, _, _).
        //resuming a continuation runs the rest of the whole delimited computation (not only
        //the body the do-site sits in) and is handled again by the deep handler: its value
        //is the value of a run of a handler that may have captured the continuation
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(ct, g), OpInvoke(_, op, ct), OpImpl(h, op, _), RunOf(r, h), PosFun(o, r).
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
    let dfacts = inject decls, lets, calls, callees, formals, actuals, rets, opdecls, opimpls, opinvokes, ruleops
        into FunDecl/1, Let/2, Call/1, Callee/2, Formal/3, Actual/3, Ret/2, OpDecl/1, OpImpl/3, OpInvoke/3, RuleOp/2;
    let x = query rules, dfacts select (x,y) from PosFun(x,y);
    x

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
    :: Fact.FunDecl(rule)
    :: Fact.OpImpl(handlerLabel, name, k)
    // the abortive case: if the rule does not resume, its value IS the value of the run
    :: Fact.Ret(Ast.exprToString(ret), handlerLabel)
    :: collectFactsExpr(ret)
    ++ List.flatMap(collectFactsStm(ret), stms)
    ++ pfacts

/// `tail` is the tail of the body this statement list belongs to (a function's return, a
/// rule's tail, a thunk's tail): resuming a continuation created here yields that value.
def collectFactsStm(tail: Ast.Expr, stm: Ast.Statement): List[Fact] =
    match stm {
        // let c = g(a1, ..., an);  -- the binder c is the call site
        case Ast.Statement.LetStm(Ast.Let.Let(c, Call(f, args))) =>
            Fact.Call(c)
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
        :: (List.flatMap(collectFactsStm(ret), stms) 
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
