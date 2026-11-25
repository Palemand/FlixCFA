use Ast.Expr.{Var, Call, Int}
use Ast.Statement.LetStm
use Ast.FunDecl.FunDecl
use Ast.Let.Let
use Ast.Program.Program

// PosFun(x, y) must mean "x ∈ [[y]]" (y points to x). For `let f = foo` the Let
// rule must therefore yield PosFun(foo', f') and NOT PosFun(f', foo').
// def foo(): Int32 = 42
// def bar(): Int32 = let f = foo; f(1)
@Test
def testPosFunLetAliasOrder(): Unit \ Assert =
    let p = Program(
        Ast.Fragment.FunDecl(FunDecl("foo", Nil, Nil, Int(42))) ::
        Ast.Fragment.FunDecl(FunDecl("bar", Nil,
            LetStm(Let("f", Var("foo"))) ::
            LetStm(Let("r", Call(Var("f"), Int(1) :: Nil))) :: Nil,
            Var("r"))) :: Nil);
    let res = solver(Anf.program(p));
    // ANF renames top-level defs first: foo%0, bar%1; then bar's binder f%2
    Assert.assertTrue(Vector.exists(q -> fst(q) == "foo%0" and snd(q) == "f%2", res));
    Assert.assertFalse(Vector.exists(q -> fst(q) == "f%2" and snd(q) == "foo%0", res))
