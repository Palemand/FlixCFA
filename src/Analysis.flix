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
        // Ret(r, f)          -- r is the return expression of function f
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

/// Collects facts from inside an expression: nested lambdas contribute their
/// own FunDecl facts (recursively), so a lambda buried in a call argument or a
/// branch is not lost. Call sites themselves are collected in collectFactsStm,
/// where the let binder gives the site its unique name.
///
/// `res` is the tail expression of the enclosing function body: it is the value a
/// continuation of a do-site in that body resumes to, so it becomes the continuation's
/// return. `collectFactsFDecl` resets it for every lambda, thunk and rule.
///
def collectFactsExpr(res: Ast.Expr, expr: Ast.Expr): List[Fact] =
    match expr {
        case Lambda(fd)          => collectFactsFDecl(fd)
        case Unary(_, e)         => collectFactsExpr(res, e)
        case Binary(e1, _, e2)   => collectFactsExpr(res, e1) ++ collectFactsExpr(res, e2)
        case Call(f, args)       => collectFactsExpr(res, f) ++ List.flatMap(collectFactsExpr(res), args)
        case IfThenElse(c, a, b) => collectFactsExpr(res, c) ++ collectFactsExpr(res, a) ++ collectFactsExpr(res ,b)
        // a do-site is always the rhs of a let, so it is handled in collectFactsStm
        case Ast.Expr.OpCall(_op, _cont, args) => List.flatMap(collectFactsExpr(res), args)
        case Ast.Expr.Handler(hName, _effName, opimpls) =>
            Fact.FunDecl(hName) :: List.flatMap(collectFactsOpImpl(hName, res), opimpls)
        case _                    => Nil
    }

/// A handler rule, named after the handler that declares it plus the operation it
/// implements (`handler%3.MyEff.inc`): the operation name is qualified, so the label
/// carries handler, effect and operation at once. Its parameters receive the invocation's
/// arguments and its value is the value of the `run` that installed the handler.
/// The `label` that `Anf` mints (`rule%n`) is deliberately unused for now.
def collectFactsOpImpl(handlerLabel: String, res: Ast.Expr, impl: Ast.OpImpl): List[Fact] = 
    let Ast.OpImpl.OpImpl(_label, name, params, stms, ret) = impl;
    let rule = handlerLabel + "." + name;
    let k = List.last(params) |> Option.getWithDefault("");
    let pfacts = params |> List.mapWithIndex((i, p) -> Fact.Formal(p, rule, i));
    Fact.RuleOp(rule, name)
    :: Fact.FunDecl(rule)
    :: Fact.OpImpl(handlerLabel, name, k)
    // the abortive case: if the rule does not resume, its value IS the value of the run
    :: Fact.Ret(Ast.exprToString(ret), handlerLabel)
    :: collectFactsExpr(res, ret)
    ++ List.flatMap(collectFactsStm(res), stms)
    ++ pfacts

def collectFactsStm(res: Ast.Expr, stm: Ast.Statement): List[Fact] =
    match stm {
        // let c = g(a1, ..., an);  -- the binder c is the call site
        case Ast.Statement.LetStm(Ast.Let.Let(c, Call(f, args))) =>
            Fact.Call(c)
            :: Fact.Callee(c, Ast.exprToString(f))
            :: List.mapWithIndex((i, a) -> Fact.Actual(c, Ast.exprToString(a), i), args)
            ++ handlerReturns(f, args)
            ++ collectFactsExpr(res, Call(f, args))
        // let x = if c then a else b;  -- post-ANF the branches are atomic
        case Ast.Statement.LetStm(Ast.Let.Let(x, IfThenElse(c, a, b))) =>
            Fact.Let(x, Ast.exprToString(a))
            :: Fact.Let(x, Ast.exprToString(b))
            :: collectFactsExpr(res, IfThenElse(c, a, b))
        // let x = E.op(a1, ..., an);  -- a do-site
        case Ast.Statement.LetStm(Ast.Let.Let(x, Ast.Expr.OpCall(opName, Ast.Cont.Cont(cont), args))) => 
            Fact.OpInvoke(x, opName, cont)
            :: Fact.FunDecl(cont)
            // resuming the continuation puts the resumed value in the do-site binder ...
            :: Fact.Formal(x, cont, 0)
            // ... and yields the value of the enclosing body
            :: Fact.Ret(Ast.exprToString(res), cont)
            :: List.mapWithIndex((i, a) -> Fact.Actual(x, Ast.exprToString(a), i), args)
            ++ List.flatMap(collectFactsExpr(res), args)
        case Ast.Statement.LetStm(Ast.Let.Let(x, e)) =>
            let head = match e {
                case Var(_)     => Fact.Let(x, Ast.exprToString(e)) :: Nil
                case Lambda(_) => Fact.Let(x, Ast.exprToString(e)) :: Nil
                case _           => Nil
            };
            head ++ collectFactsExpr(res, e)
        case Ast.Statement.FunDeclStm(fdecl) => collectFactsFDecl(fdecl)
    }

/// `run { e } with h` becomes `let res = h(thunk)` in ANF, and the handler has no body in
/// our AST, so the two ways a run can produce a value are recorded here: the thunk's tail
/// (the handled computation ran to completion) and every rule's tail (abortive handler,
/// recorded in collectFactsOpImpl).
def handlerReturns(f: Ast.Expr, args: List[Ast.Expr]): List[Fact] =
    match f {
        case Ast.Expr.Handler(hName, _effName, _impls) =>
            List.flatMap(a -> match a {
                case Lambda(FunDecl(_, _, _, tail)) => Fact.Ret(Ast.exprToString(tail), hName) :: Nil
                case _                              => Nil
            }, args)
        case _ => Nil
    }

def collectFactsFDecl(fdecl: Ast.FunDecl): List[Fact] =
    let Ast.FunDecl.FunDecl(funname, params, stms, ret) = fdecl;
    let pfacts = params |> List.mapWithIndex((i, p) -> Fact.Formal(p, funname, i));
    Fact.Ret(Ast.exprToString(ret), funname) 
        :: Fact.FunDecl(funname) 
        :: (List.flatMap(collectFactsStm(ret), stms) 
        ++ collectFactsExpr(ret, ret)) 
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
