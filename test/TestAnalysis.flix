use Ast.SurfaceExpr.{Let, Var, Call, Int, Bool, Binary, IfThenElse, OpCall, Run, Handler}
use Ast.SurfaceOpDecl.SurfaceOpDecl
use Ast.SurfaceOpImpl.SurfaceOpImpl
use Ast.Cont.Cont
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

///
/// A function-valued operation argument: the only value flow that is observable today,
/// since constants (`Int(1)`, `x + 1`) are never value sources in this analysis.
///
///     eff MyEff { def inv(f: Unit -> Int32): Unit -> Int32 }
///     def give(u: Unit): Int32 = 1
///     def foo(): Unit -> Int32 =
///         run { MyEff.inv(give) } with handler MyEff { def inv(f, k) = k(f) }   // resume
///         run { MyEff.inv(give) } with handler MyEff { def inv(f, k) = f }      // abortive
///
def opInvocationProgram(resume: Bool): Ast.SurfaceProgram =
    let ruleBody = if (resume) Call(Var("k"), Var("f") :: Nil) else Var("f");
    SurfaceProgram(
        Ast.SurfaceFrag.EffDecl("MyEff", SurfaceOpDecl("MyEff.inv", "f" :: Nil) :: Nil)
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("give", "u" :: Nil, Int(1)))
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
                Run(OpCall("MyEff.inv", Cont("cont$2$15"), Var("give") :: Nil),
                    Handler("MyEff",
                        SurfaceOpImpl("MyEff.inv", "f" :: "k" :: Nil, ruleBody) :: Nil)))) :: Nil)

// An operation invocation is not a call: the argument is handed to the rule, the
// continuation is a value in `[[k]]`, and the do-site binder is fed by *resumption* only.
// ANF names: give%0, foo%1, handler%3, f%5, k%6, t%7 = k(f), thunk%8,
//            t%9 = the do-site binder, t%10 = the run's result.
// The rule is named `handler%3.MyEff.inv` (handler + qualified operation); the `rule%n`
// label that Anf also mints is not used.
@Test
def testPosFunOpInvocationResume(): Unit \ Assert =
    let res = solver(Anf.program(opInvocationProgram(true)));
    // the invocation hands the argument to the rule
    Assert.assertTrue(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "f%5", res));
    // the continuation is a possible callee of `k`, and the rule is a value of the operation
    Assert.assertTrue(Vector.exists(q -> fst(q) == "cont$2$15" and snd(q) == "k%6", res));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "handler%3.MyEff.inv" and snd(q) == "MyEff.inv", res));
    // resuming `k(f)` puts the resumed value in the do-site binder ...
    Assert.assertTrue(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "t%9", res));
    // ... and the run's result is the value of the thunk
    Assert.assertTrue(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "t%10", res))

// If the rule never calls the continuation there is no resumption, so the do-site binder
// must stay empty -- in particular the rule's value must NOT be returned to the do-site,
// only to the run. ANF names: thunk%7, t%8 = do-site binder, t%9 = the run's result.
@Test
def testPosFunOpInvocationAbortive(): Unit \ Assert =
    let res = solver(Anf.program(opInvocationProgram(false)));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "f%5", res));
    // abortive handler: the rule's value is the value of the run
    Assert.assertTrue(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "t%9", res));
    // and the do-site never completes
    Assert.assertFalse(Vector.exists(q -> fst(q) == "give%0" and snd(q) == "t%8", res))
