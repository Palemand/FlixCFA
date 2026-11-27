use Ast.SurfaceExpr.{Let, Var, Call, Int, Bool, Binary, IfThenElse}
use Ast.SurfaceFunDecl.SurfaceFunDecl
use Ast.SurfaceProgram.SurfaceProgram
use Ast.BinOp

// PosFun(x, y) must mean "x ∈ [[y]]" (y points to x). For `let f = foo` the Let
// rule must therefore yield PosFun(foo', f') and NOT PosFun(f', foo').
// def foo(): Int32 = 42
// def bar(): Int32 = let f = foo; f(1)
@Test
def testPosFunLetAliasOrder(): Unit \ Assert =
    let p = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil, Int(42))) ::
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("bar", Nil,
            Let("f", Var("foo"),
                Let("r", Call(Var("f"), Int(1) :: Nil), Var("r"))))) :: Nil);
    let res = solver(Anf.program(p));
    // ANF renames top-level defs first: foo%0, bar%1; then bar's binder f%2
    Assert.assertTrue(Vector.exists(q -> fst(q) == "foo%0" and snd(q) == "f%2", res));
    Assert.assertFalse(Vector.exists(q -> fst(q) == "f%2" and snd(q) == "foo%0", res))

// A function value bound by a let *inside an if-branch* must flow to the callee's
// parameter (this program could not be deserialized before the two-layer AST).
// def bar(f) = f(2)
// def inc(x) = x + 1
// def dec(x) = x - 1
// def baz() = if (true) { let g = inc; bar(g) } else { bar(dec) }
// ANF names: bar%0, inc%1, dec%2, baz%3, bar's param f%4, the branch binder g%10.
@Test
def testPosFunLetInIfBranch(): Unit \ Assert =
    let p = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("bar", "f" :: Nil, Call(Var("f"), Int(2) :: Nil))) ::
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("inc", "x" :: Nil, Binary(Var("x"), BinOp.Add, Int(1)))) ::
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("dec", "x" :: Nil, Binary(Var("x"), BinOp.Sub, Int(1)))) ::
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("baz", Nil,
            IfThenElse(Bool(true),
                Let("g", Var("inc"), Call(Var("bar"), Var("g") :: Nil)),
                Call(Var("bar"), Var("dec") :: Nil)))) :: Nil);
    let res = solver(Anf.program(p));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "inc%1" and snd(q) == "g%10", res));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "inc%1" and snd(q) == "f%4", res));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "dec%2" and snd(q) == "f%4", res))
