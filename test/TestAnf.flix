use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse}
use Ast.Statement.{LetStm, FunDeclStm}
use Ast.{BinOp, UnOp}
use Ast.Program.Program
use Ast.FunDecl.FunDecl
use Ast.Let.Let

// def f(x) = x + 1
// ANF: def f%0(x%1) = let t%2 = x%1 + 1; t%2
@Test
def testAnfArith(): Unit \ Assert =
    let input = Program(
        Ast.Fragment.FunDecl(FunDecl("f", "x" :: Nil, Nil, Binary(Var("x"), BinOp.Add, Int(1)))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("f%0", "x%1" :: Nil,
            LetStm(Let("t%2", Binary(Var("x%1"), BinOp.Add, Int(1)))) :: Nil,
            Var("t%2"))) :: Nil);
    Assert.assertEq({expected = expected}, Anf.program(input))

// def g() = let x = 1; let x = 2; x
// ANF: def g%0() = let x%1 = 1; let x%2 = 2; x%2   (shadowing removed)
@Test
def testAnfShadowing(): Unit \ Assert =
    let input = Program(
        Ast.Fragment.FunDecl(FunDecl("g", Nil,
            LetStm(Let("x", Int(1))) :: LetStm(Let("x", Int(2))) :: Nil,
            Var("x"))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("g%0", Nil,
            LetStm(Let("x%1", Int(1))) :: LetStm(Let("x%2", Int(2))) :: Nil,
            Var("x%2"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def h(c) = if c then 1 else 2
// ANF: def h%0(c%1) = let t%2 = if c%1 then 1 else 2; t%2
@Test
def testAnfIf(): Unit \ Assert =
    let input = Program(
        Ast.Fragment.FunDecl(FunDecl("h", "c" :: Nil, Nil,
            IfThenElse(Var("c"), Int(1), Int(2)))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("h%0", "c%1" :: Nil,
            LetStm(Let("t%2", IfThenElse(Var("c%1"), Int(1), Int(2)))) :: Nil,
            Var("t%2"))) :: Nil);
    Assert.assertEq({expected = expected}, Anf.program(input))

// def main() = f(g(1), 2)
// ANF: def main%0() = let t%1 = g(1); let t%2 = f(t%1, 2); t%2
// (f and g are free variables: references to top-level defs, pass through unchanged)
@Test
def testAnfCallArgs(): Unit \ Assert =
    let input = Program(
        Ast.Fragment.FunDecl(FunDecl("main", Nil, Nil,
            Call(Var("f"), Call(Var("g"), Int(1) :: Nil) :: Int(2) :: Nil))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("main%0", Nil,
            LetStm(Let("t%1", Call(Var("g"), Int(1) :: Nil)))
                :: LetStm(Let("t%2", Call(Var("f"), Var("t%1") :: Int(2) :: Nil)))
                :: Nil,
            Var("t%2"))) :: Nil);
    Assert.assertEq({expected = expected}, Anf.program(input))

// -(x + 1) at expression level
// ANF: let t%0 = x + 1; let t%1 = -t%0; t%1
@Test
def testAnfUnary(): Unit \ Assert =
    let (lets, tail) = Anf.expr(Unary(UnOp.Neg, Binary(Var("x"), BinOp.Add, Int(1))));
    let expectedLets =
        Let("t%0", Binary(Var("x"), BinOp.Add, Int(1)))
            :: Let("t%1", Unary(UnOp.Neg, Var("t%0")))
            :: Nil;
    Assert.assertEq({expected = expectedLets}, lets);
    Assert.assertEq({expected = Var("t%1")}, tail)

// def m() = let f = fn y -> y + 1; let a = f(5); a
// The input is not ANF (compound rhs, shadowable names); the output must be.
// The lambda label is already unique, so ANF keeps it unchanged.
@Test
def testAnfLambda(): Unit \ Assert =
    let input = Program(
        Ast.Fragment.FunDecl(FunDecl("m", Nil,
            LetStm(Let("f", Lambda(FunDecl("lam$1$1", "y" :: Nil, Nil,
                Binary(Var("y"), BinOp.Add, Int(1))))))
                :: LetStm(Let("a", Call(Var("f"), Int(5) :: Nil)))
                :: Nil,
            Var("a"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertFalse(Anf.isAnf(input));
    Assert.assertTrue(Anf.isAnf(actual));
    // the lambda label survives ANF unchanged (it is not a binder)
    match actual {
        case Program(Ast.Fragment.FunDecl(FunDecl(_, _, LetStm(Let(_, Lambda(FunDecl(label, _, _, _)))) :: _, _)) :: Nil) =>
            Assert.assertEq({expected = "lam$1$1"}, label)
        case _ => Assert.assertTrueWithMsg(false, "unexpected ANF shape")
    }
