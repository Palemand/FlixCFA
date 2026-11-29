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
        // FunDecl(l)        -- l is a function label
        // Let(x, e)         -- let x = e, where e is a var name or lambda label
        // Call(c)           -- c is a call site (the let binder of the call)
        // Callee(c, g)      -- at call site c the callee expression is g
        // Formal(a, f, i)   -- a is the i-th formal parameter of function f
        // Actual(c, e, i)   -- e is the i-th actual argument at call site c
        // Ret(r, f)         -- r is the return expression of function f
        // Handler(e)        -- e is the effect handled by the handler
        // OpDecl(o)         -- o is the operation declared
        // OpImpl(h, o, k)   -- h is the handler, o is the operation implemented, k is cont param
        // OpCall(c, op, cont)-- c is callsite, op is operation (Eff.op) and cont is the hidden continuation function, we can call laters

        // PosFun(x, y) means "x ∈ [[y]]" (y points to x), consistently in all rules.

        PosFun(x, x) :- FunDecl(x). //function labels are their own value
        PosFun(y, x) :- Let(x, e), PosFun(y, e). //let-bindings: let x = e; y ∈ [[e]] implies y ∈ [[x]]

        //argument flow: the i-th actual at c flows into the i-th formal of every lambda g points to
        PosFun(o, a) :- Call(c), Callee(c, g), PosFun(f, g), Formal(a, f, i), Actual(c, e, i), PosFun(o, e).
        //return flow: the return value of every lambda g points to flows back to call site c
        PosFun(o, c) :- Call(c), Callee(c, g), PosFun(f, g), Ret(r, f), PosFun(o, r).

        PosFun(x, x) :- OpDecl(x).
        PosFun(rule, op) :- OpImpl(rule, op, _), OpDecl(op).

        //bind argument flow
        PosFun(o, a) :- OpCall(c, op, cont), OpImpl(hid, op, k), OpDecl(op), Formal(a, hid, i), Actual(c, e, i), PosFun(o, e).
        
        //continuation
        PosFun(cont, k) :- OpCall(c, op, cont), OpImpl(hand, op, k).

        // cont \in [k] :- hvis der er et Opcall med cont labelen, til f, som er en en Opimpl og har en k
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
    let opimpls = List.foldLeft((acc, x) -> match x {case Fact.OpImpl(effname, name, k) => (effname, name, k) :: acc case _ => acc}, List.empty(), facts);
    let opcalls = List.foldLeft((acc, x) -> match x {case Fact.OpCall(callsite, opname, cont) => (callsite, opname, cont) :: acc case _ => acc}, List.empty(), facts);
    let dfacts = inject decls, lets, calls, callees, formals, actuals, rets, opdecls, opimpls, opcalls
        into FunDecl/1, Let/2, Call/1, Callee/2, Formal/3, Actual/3, Ret/2, OpDecl/1, OpImpl/3, OpCall/3;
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
    case OpImpl(String, String, String) //handlerid+eff.op, eff.op, "k"
    case OpCall(String, String, String) //callsite, eff.op, contlabel 
}

/// Collects facts from inside an expression: nested lambdas contribute their
/// own FunDecl facts (recursively), so a lambda buried in a call argument or a
/// branch is not lost. Call sites themselves are collected in collectFactsStm,
/// where the let binder gives the site its unique name.
def collectFactsExpr(res: Ast.Expr, expr: Ast.Expr): List[Fact] =
    match expr {
        case Lambda(fd)          => collectFactsFDecl(fd)
        case Unary(_, e)         => collectFactsExpr(res, e)
        case Binary(e1, _, e2)   => collectFactsExpr(res, e1) ++ collectFactsExpr(res, e2)
        case Call(f, args)       => collectFactsExpr(res, f) ++ List.flatMap(collectFactsExpr(res), args)
        case IfThenElse(c, a, b) => collectFactsExpr(res, c) ++ collectFactsExpr(res, a) ++ collectFactsExpr(res ,b)
        case Ast.Expr.Handler(hName, _effName, opimpls) =>  List.flatMap(collectFactsOpImpl(hName, res), opimpls)
        case _                    => Nil
    }

def collectFactsOpImpl(handlerid: String, res: Ast.Expr, impl: Ast.OpImpl): List[Fact] = 
    let Ast.OpImpl.OpImpl(_label, name, params, stms, ret) = impl;
    let k = List.last(params) |> Option.getWithDefault("undefined");
    Fact.OpImpl(handlerid+name, name, k) 
    :: Fact.Ret(Ast.exprToString(ret), name)  
    //todo: add normal function stuffs
    :: collectFactsExpr(res, ret) ++ List.flatMap(collectFactsStm(res), stms)

def collectFactsStm(res: Ast.Expr, stm: Ast.Statement): List[Fact] =
    match stm {
        // let c = g(a1, ..., an);  -- the binder c is the call site
        case Ast.Statement.LetStm(Ast.Let.Let(c, Call(f, args))) =>
            Fact.Call(c)
            :: Fact.Callee(c, Ast.exprToString(f))
            :: List.mapWithIndex((i, a) -> Fact.Actual(c, Ast.exprToString(a), i), args)
            ++ collectFactsExpr(res, Call(f, args))
        // let x = if c then a else b;  -- post-ANF the branches are atomic
        case Ast.Statement.LetStm(Ast.Let.Let(x, IfThenElse(c, a, b))) =>
            Fact.Let(x, Ast.exprToString(a))
            :: Fact.Let(x, Ast.exprToString(b))
            :: collectFactsExpr(res, IfThenElse(c, a, b))
        case Ast.Statement.LetStm(Ast.Let.Let(x, Ast.Expr.OpCall(opName, Ast.Cont.Cont(cont), args))) => 
            Fact.FunDecl(cont) // adding the "callable" continuation
            :: Fact.Formal("${cont}.p", cont, 0) //single (just like me frfr) formal param for continuation. 
            :: Fact.Ret(Ast.exprToString(res), cont) // adding the return of the continuation
            //:: Fact.Let(opName, cont) // cont \in effect.operation
            :: Fact.OpCall(x, opName, cont)
            :: Fact.Call(x)
            :: Fact.Callee(x, opName)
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
