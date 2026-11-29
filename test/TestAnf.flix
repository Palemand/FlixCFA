use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse, OpCall, Handler}
use Ast.Cont.Cont
use Ast.OpImpl.OpImpl
use Ast.EffDecl.EffDecl
use Ast.OpDecl.OpDecl
use Ast.SurfaceOpImpl.SurfaceOpImpl
use Ast.SurfaceOpDecl.SurfaceOpDecl
use Ast.Statement.{LetStm, FunDeclStm}
use Ast.{BinOp, UnOp, SurfaceExpr}
use Ast.Program.Program
use Ast.SurfaceProgram.SurfaceProgram
use Ast.SurfaceFunDecl.SurfaceFunDecl
use Ast.FunDecl.FunDecl
use Ast.Let.Let

// Inputs are surface ASTs (qualified `SurfaceExpr.*` tags); expected outputs are
// flat ANF ASTs (unqualified `Ast.Expr`/`Ast.Statement` tags).

// def f(x) = x + 1
// ANF: def f%0(x%1) = let t%2 = x%1 + 1; t%2
@Test
def testAnfArith(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("f", "x" :: Nil, SurfaceExpr.Binary(SurfaceExpr.Var("x"), BinOp.Add, SurfaceExpr.Int(1)))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("f%0", "x%1" :: Nil,
            LetStm(Let("t%2", Binary(Var("x%1"), BinOp.Add, Int(1)))) :: Nil,
            Var("t%2"))) :: Nil);
    Assert.assertEq({expected = expected}, Anf.program(input))

// def g() = let x = 1; let x = 2; x
// ANF: def g%0() = let x%1 = 1; let x%2 = 2; x%2   (shadowing removed)
@Test
def testAnfShadowing(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("g", Nil,
            SurfaceExpr.Let("x", SurfaceExpr.Int(1),
                SurfaceExpr.Let("x", SurfaceExpr.Int(2), SurfaceExpr.Var("x"))))) :: Nil);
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
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("h", "c" :: Nil,
            SurfaceExpr.IfThenElse(SurfaceExpr.Var("c"), SurfaceExpr.Int(1), SurfaceExpr.Int(2)))) :: Nil);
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
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("main", Nil,
            SurfaceExpr.Call(SurfaceExpr.Var("f"),
                SurfaceExpr.Call(SurfaceExpr.Var("g"), SurfaceExpr.Int(1) :: Nil) :: SurfaceExpr.Int(2) :: Nil))) :: Nil);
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
    let (stmts, tail) = Anf.expr(SurfaceExpr.Unary(UnOp.Neg,
        SurfaceExpr.Binary(SurfaceExpr.Var("x"), BinOp.Add, SurfaceExpr.Int(1))));
    let expectedStmts =
        LetStm(Let("t%0", Binary(Var("x"), BinOp.Add, Int(1))))
            :: LetStm(Let("t%1", Unary(UnOp.Neg, Var("t%0"))))
            :: Nil;
    Assert.assertEq({expected = expectedStmts}, stmts);
    Assert.assertEq({expected = Var("t%1")}, tail)

// def m() = let f = fn y -> y + 1; let a = f(5); a
// The input is a surface AST (not ANF); the output must be ANF.
// The lambda label is already unique, so ANF keeps it unchanged.
@Test
def testAnfLambda(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("m", Nil,
            SurfaceExpr.Let("f", SurfaceExpr.Lambda(SurfaceFunDecl("lam$1$1", "y" :: Nil,
                    SurfaceExpr.Binary(SurfaceExpr.Var("y"), BinOp.Add, SurfaceExpr.Int(1)))),
                SurfaceExpr.Let("a", SurfaceExpr.Call(SurfaceExpr.Var("f"), SurfaceExpr.Int(5) :: Nil),
                    SurfaceExpr.Var("a"))))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertTrue(Anf.isAnf(actual));
    // the lambda label survives ANF unchanged (it is not a binder)
    match actual {
        case Program(Ast.Fragment.FunDecl(FunDecl(_, _, LetStm(Let(_, Lambda(FunDecl(label, _, _, _)))) :: _, _)) :: Nil) =>
            Assert.assertEq({expected = "lam$1$1"}, label)
        case _ => Assert.assertTrueWithMsg(false, "unexpected ANF shape")
    }

// def foo() = if (true) { let x = 4; x } else { 2 }
// ANF: def foo%0() = let x%1 = 4; let t%2 = if true then x%1 else 2; t%2
// (the branch let is hoisted before the if)
@Test
def testAnfLetInIf(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
            SurfaceExpr.IfThenElse(SurfaceExpr.Bool(true),
                SurfaceExpr.Let("x", SurfaceExpr.Int(4), SurfaceExpr.Var("x")),
                SurfaceExpr.Int(2)))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("foo%0", Nil,
            LetStm(Let("x%1", Int(4)))
                :: LetStm(Let("t%2", IfThenElse(Bool(true), Var("x%1"), Int(2))))
                :: Nil,
            Var("t%2"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def s(x) = if (true) { let x = 1; x } else { x }
// ANF: def s%0(x%1) = let x%2 = 1; let t%3 = if true then x%2 else x%1; t%3
// The then-branch binder must not leak into the else-branch.
@Test
def testAnfLetScope(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("s", "x" :: Nil,
            SurfaceExpr.IfThenElse(SurfaceExpr.Bool(true),
                SurfaceExpr.Let("x", SurfaceExpr.Int(1), SurfaceExpr.Var("x")),
                SurfaceExpr.Var("x")))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("s%0", "x%1" :: Nil,
            LetStm(Let("x%2", Int(1)))
                :: LetStm(Let("t%3", IfThenElse(Bool(true), Var("x%2"), Var("x%1"))))
                :: Nil,
            Var("t%3"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def m() = { def g(n) = g(n); g(1) }
// ANF: def m%0() = def g%1(n%2) = (let t%3 = g%1(n%2); t%3); let t%4 = g%1(1); t%4
// The recursive call inside g's body must refer to the renamed g%1.
@Test
def testAnfLocalDefRec(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("m", Nil,
            SurfaceExpr.LocalDef("g", "n" :: Nil,
                SurfaceExpr.Call(SurfaceExpr.Var("g"), SurfaceExpr.Var("n") :: Nil),
                SurfaceExpr.Call(SurfaceExpr.Var("g"), SurfaceExpr.Int(1) :: Nil)))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("m%0", Nil,
            FunDeclStm(FunDecl("g%1", "n%2" :: Nil,
                LetStm(Let("t%3", Call(Var("g%1"), Var("n%2") :: Nil))) :: Nil,
                Var("t%3")))
                :: LetStm(Let("t%4", Call(Var("g%1"), Int(1) :: Nil)))
                :: Nil,
            Var("t%4"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def m(x) = E.op(x + 1)
// ANF: def m%0(x%1) = let t%2 = x%1 + 1; let t%3 = E.op(t%2)[cont$3$13]; t%3
// (an op call is a compound bound to a temporary; the op name is not renamed, and the
// continuation label is minted from the do-site's source position, like `lam$`)
@Test
def testAnfOpCall(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("m", "x" :: Nil,
            SurfaceExpr.OpCall("E.op", Cont("cont$3$13"),
                SurfaceExpr.Binary(SurfaceExpr.Var("x"), BinOp.Add, SurfaceExpr.Int(1)) :: Nil))) :: Nil);
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("m%0", "x%1" :: Nil,
            LetStm(Let("t%2", Binary(Var("x%1"), BinOp.Add, Int(1))))
                :: LetStm(Let("t%3", OpCall("E.op", Cont("cont$3$13"), Var("t%2") :: Nil)))
                :: Nil,
            Var("t%3"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def h(f) = run { f(1) } with handler E { def op(x, k) = k(x) }
// ANF: the run block becomes a call of the (atomic) handler on a fresh thunk;
// the body's statements stay inside the thunk:
//   def h%0(f%1) =
//       let t%9 = (handler%2 E { def E.op(x%4, k%5) = let t%6 = k%5(x%4); t%6 })(thunk%7);
//       t%9
//   where thunk%7 = () -> let t%8 = f%1(1); t%8
// (the handler name is minted before its rules; each rule gets a `rule%n` label before
// its params, so the continuation `k` stays the last param)
@Test
def testAnfRun(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("h", "f" :: Nil,
            SurfaceExpr.Run(
                SurfaceExpr.Call(SurfaceExpr.Var("f"), SurfaceExpr.Int(1) :: Nil),
                SurfaceExpr.Handler("E",
                    SurfaceOpImpl("E.op", "x" :: "k" :: Nil,
                        SurfaceExpr.Call(SurfaceExpr.Var("k"), SurfaceExpr.Var("x") :: Nil)) :: Nil)))) :: Nil);
    let hnd = Handler("handler%2", "E",
        OpImpl("rule%3", "E.op", "x%4" :: "k%5" :: Nil,
            LetStm(Let("t%6", Call(Var("k%5"), Var("x%4") :: Nil))) :: Nil,
            Var("t%6")) :: Nil);
    let thunk = Lambda(FunDecl("thunk%7", Nil,
        LetStm(Let("t%8", Call(Var("f%1"), Int(1) :: Nil))) :: Nil,
        Var("t%8")));
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("h%0", "f%1" :: Nil,
            LetStm(Let("t%9", Call(hnd, thunk :: Nil))) :: Nil,
            Var("t%9"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// def m(x) = run { E.op(x) } with handler E { def op(x, k) = k(x) }
// The handled do-site inside the thunk keeps its own continuation label `cont$2$15`
// (minted from its source position); nothing else about the run desugaring changes.
@Test
def testAnfOpCallInRun(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("m", "x" :: Nil,
            SurfaceExpr.Run(
                SurfaceExpr.OpCall("E.op", Cont("cont$2$15"), SurfaceExpr.Var("x") :: Nil),
                SurfaceExpr.Handler("E",
                    SurfaceOpImpl("E.op", "x" :: "k" :: Nil,
                        SurfaceExpr.Call(SurfaceExpr.Var("k"), SurfaceExpr.Var("x") :: Nil)) :: Nil)))) :: Nil);
    let hnd = Handler("handler%2", "E",
        OpImpl("rule%3", "E.op", "x%4" :: "k%5" :: Nil,
            LetStm(Let("t%6", Call(Var("k%5"), Var("x%4") :: Nil))) :: Nil,
            Var("t%6")) :: Nil);
    let thunk = Lambda(FunDecl("thunk%7", Nil,
        LetStm(Let("t%8", OpCall("E.op", Cont("cont$2$15"), Var("x%1") :: Nil))) :: Nil,
        Var("t%8")));
    let expected = Program(
        Ast.Fragment.FunDecl(FunDecl("m%0", "x%1" :: Nil,
            LetStm(Let("t%9", Call(hnd, thunk :: Nil))) :: Nil,
            Var("t%9"))) :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))

// Effect declarations pass through unchanged (op names and params are not renamed)
// and do not consume fresh names: the def is still f%0.
@Test
def testAnfEffDeclPassthrough(): Unit \ Assert =
    let input = SurfaceProgram(
        Ast.SurfaceFrag.EffDecl("E", SurfaceOpDecl("E.op", "x" :: Nil) :: Nil)
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("f", Nil, SurfaceExpr.Int(1)))
            :: Nil);
    let expected = Program(
        Ast.Fragment.EffDecl(EffDecl("E", OpDecl("E.op", "x" :: Nil) :: Nil))
            :: Ast.Fragment.FunDecl(FunDecl("f%0", Nil, Nil, Int(1)))
            :: Nil);
    let actual = Anf.program(input);
    Assert.assertEq({expected = expected}, actual);
    Assert.assertTrue(Anf.isAnf(actual))
