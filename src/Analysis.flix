use Ast.Expr.Var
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
    let fdecls = inject fst (facts) into FunDecl/1;
    let lets = inject snd (facts) into Let/2;
    let x = query rules, fdecls, lets select (x,y) from PosFun(x,y);
    x

def getfdecls(program: Program): Set[String] =
    let Program(lst) = program;
    let f = (a: Ast.Fragment) -> match a {case Ast.Fragment.FunDecl(FunDecl(name, _fun)) => name };
    let x: List[String] = lst |> List.map(f);
    x |> List.toSet




def collectFactsStm(stm: Ast.Statement): (Set[String], Set[(String, String)]) =
    match stm {
        case Ast.Statement.LetStm(Ast.Let.Let(str, expr) ) => 
            let exprmatch = match expr {
                case Var(s) => s
                case e => "${e}"
            };
            (Set.empty(), Set#{(str, exprmatch)})
        case Ast.Statement.FunDeclStm(_ ) => ??? //todo
    }

def collectFactsFDecl(fdecl: Ast.FunDecl): (Set[String], Set[(String, String)]) =
    let Ast.FunDecl.FunDecl(funname, Ast.Fun.Fun(_params, stms, _ret)) = fdecl;
    let (funs, lets) = List.foldLeft((
        (acc, a) -> 
            let (funs, lets) = collectFactsStm(a);
            let (accfuns, acclets) = acc;
            (Set.union(funs, accfuns), Set.union(lets, acclets))
    ), (Set.empty(), Set.empty()), stms);
    (Set.union(funs, Set#{funname}), lets)


def collectFactsFragment(fragment: Ast.Fragment): (Set[String], Set[(String, String)]) =
    match fragment {
        case Ast.Fragment.FunDecl(fdecl) => collectFactsFDecl(fdecl)
    }

//recursive decent
def collectFactsProgram(program: Program): (Set[String], Set[(String, String)]) = 
    let Program(lst) = program;
    let x = List.map(collectFactsFragment, lst);
    List.foldLeft((
        (acc, a) -> 
            let (funs, lets) = a;
            let (accfuns, acclets) = acc;
            (Set.union(funs, accfuns), Set.union(lets, acclets))
    ), (Set.empty(), Set.empty()), x)

def printFacts(facts: (Set[String], Set[(String, String)])): Unit \ IO =
    println("Fdecls\n");
    Set.forEach(println, fst(facts));
    println("Lets\n");
    Set.forEach(x -> println("let ${fst(x)} = ${snd(x)};"), snd(facts));
    ()
