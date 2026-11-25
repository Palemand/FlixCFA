use Ast.Expr.{Lambda, Var, Unary, Binary, Call, IfThenElse}
use Ast.FunDecl.FunDecl
use Ast.Program.Program
use Ast.Program

def solver(program: Ast.Program): Vector[(String, String)] =
    let rules = #{
        //fact forms
        // FunDecl(x)
        // Let(x, e)
        // Call(c)
        // Formal(a, f, i)
        // Actual(e, c, i)
        // Ret(r, f)

        PosFun(x, x) :- FunDecl(x). //fundecls 
        PosFun(y, x) :- Let(x, e), PosFun(y, e). //let-bindings (let x = e;) 


        PosFun(y, afi) :- PosFun(y, ei), PosFun(f, e), Formal(afi, f, i), Actual(ei, c, i), Call(c).
        PosFun(y, c) :- PosFun(y, eret), Call(c), PosFun(f, e), Ret(eret, f).
    };
    let facts = collectFactsProgram(program);
    let decls = List.foldLeft((acc, x) -> match x {case Fact.FunDecl(str) => str :: acc case _ => acc}, List.empty(), facts);
    let lets = List.foldLeft((acc, x) -> match x {case Fact.Let(str, str2) => (str, str2) :: acc case _ => acc}, List.empty(), facts);
    let calls = List.foldLeft((acc, x) -> match x {case Fact.Call(str) => str :: acc case _ => acc}, List.empty(), facts);
    let formals = List.foldLeft((acc, x) -> match x {case Fact.Formal(str, str2, i) => (str, str2, i) :: acc case _ => acc}, List.empty(), facts);
    let actuals = List.foldLeft((acc, x) -> match x {case Fact.Actual(str, str2, i) => (str, str2, i) :: acc case _ => acc}, List.empty(), facts);
    let rets = List.foldLeft((acc, x) -> match x {case Fact.Ret(str, str2) => (str, str2) :: acc case _ => acc}, List.empty(), facts);
    let dfacts = inject decls, lets, calls, formals, actuals, rets into FunDecl/1, Let/2, Call/1, Formal/3, Actual/3, Ret/2;
    let x = query rules, dfacts select (x,y) from PosFun(x,y);
    x

enum Fact with Eq, Order, ToString {
    case FunDecl(String)
    case Let(String, String)
    case Call(String)
    case Formal(String, String, Int32)
    case Actual(String, String, Int32)
    case Ret(String, String)
}

/// Collects facts from inside an expression: nested lambdas contribute their
/// own FunDecl facts (recursively), so a lambda buried in a call argument or a
/// branch is not lost.
def collectFactsExpr(expr: Ast.Expr): List[Fact] =
    match expr {
        case Lambda(fd)          => collectFactsFDecl(fd)
        case Unary(_, e)         => collectFactsExpr(e)
        case Binary(e1, _, e2)   => collectFactsExpr(e1) ++ collectFactsExpr(e2)
        case Call(f, args)       => collectFactsExpr(f) 
                                    ++ List.flatMap(collectFactsExpr, args) 
                                    ++ List.mapWithIndex((i, a) -> Fact.Actual(Ast.exprToString(f), Ast.exprToString(a), i), args)
        case IfThenElse(c, ifb, elb) => collectFactsExpr(c) ++ collectFactsExpr(a) ++ collectFactsExpr(b)
        case _                    => Nil
    }

def collectFactsStm(stm: Ast.Statement): List[Fact] =
    match stm {
        case Ast.Statement.LetStm(Ast.Let.Let(str, Ast.Expr.IfThenElse(_, ifb, elb))) =>
            Fact.Let(str, Ast.exprToString(ifb)) :: 
            Fact.Let(str, Ast.exprToString(elb)) :: List.empty()
        case Ast.Statement.LetStm(Ast.Let.Let(str, expr)) =>
            Fact.Let(str, Ast.exprToString(expr)) :: collectFactsExpr(expr)
        case Ast.Statement.FunDeclStm(fdecl) => collectFactsFDecl(fdecl)
    }

def collectFactsFDecl(fdecl: Ast.FunDecl): List[Fact] =
    let Ast.FunDecl.FunDecl(funname, params, stms, ret) = fdecl;
    let pfacts = params |> List.mapWithIndex((i, p) -> Fact.Formal(p, funname, i));
    Fact.Ret(Ast.exprToString(ret), funname) 
        :: Fact.FunDecl(funname) 
        :: (List.flatMap(collectFactsStm, stms) 
        ++ collectFactsExpr(ret)) 
        ++ pfacts

def collectFactsFragment(fragment: Ast.Fragment): List[Fact] =
    match fragment {
        case Ast.Fragment.FunDecl(fdecl) => collectFactsFDecl(fdecl)
    }

//recursive decent
def collectFactsProgram(program: Program): List[Fact] = 
    let Program(lst) = program;
    let x = List.flatMap(collectFactsFragment, lst);
    x

def printFacts(facts: List[Fact]): Unit \ IO =
    println("Fdecls\n");
    List.forEach(println, facts)
