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

// A run whose handled body never performs an operation: no rule contributes, so the run's
// value can only come from the thunk. The rule is abortive with a constant tail, so nothing
// else can feed the result.
// def c(): Int32 = 1
// def g(f) = f
// def foo() = run { g(c) } with handler MyEff { def inc(x, k) = 0 }
// ANF names: c%0, g%1, foo%2, f%3, handler%4, rule%5, x%6, k%7, thunk%8,
//            t%9 = g(c), t%10 = the run's result.
@Test
def testPosFunRunCompletedWithoutOp(): Unit \ Assert =
    let p = SurfaceProgram(
        Ast.SurfaceFrag.EffDecl("MyEff", SurfaceOpDecl("MyEff.inc", "x" :: Nil) :: Nil)
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("c", Nil, Int(1)))
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("g", "f" :: Nil, Var("f")))
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
                Run(Call(Var("g"), Var("c") :: Nil),
                    Handler("MyEff",
                        SurfaceOpImpl("MyEff.inc", "x" :: "k" :: Nil, Int(0)) :: Nil)))) :: Nil);
    let res = solver(Anf.program(p));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "c%0" and snd(q) == "t%10", res))

// A handler bound to a let and applied through the binder: the callee of the run call is a
// variable, so the run result must not depend on the handler being syntactically a value.
// def c(): Int32 = 1
// def foo() = let h = handler MyEff { def inc(x, k) = 0 }; h(() -> c)
// ANF names: c%0, foo%1, handler%2, rule%3, x%4, k%5, h%6, t%7 = the run's result, th = thunk.
@Test
def testPosFunHandlerBoundByLet(): Unit \ Assert =
    let p = SurfaceProgram(
        Ast.SurfaceFrag.EffDecl("MyEff", SurfaceOpDecl("MyEff.inc", "x" :: Nil) :: Nil)
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("c", Nil, Int(1)))
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
                Let("h", Handler("MyEff", SurfaceOpImpl("MyEff.inc", "x" :: "k" :: Nil, Int(0)) :: Nil),
                    Call(Var("h"), Ast.SurfaceExpr.Lambda(SurfaceFunDecl("th", Nil, Var("c"))) :: Nil)))) :: Nil);
    let res = solver(Anf.program(p));
    Assert.assertTrue(Vector.exists(q -> fst(q) == "c%0" and snd(q) == "t%7", res))

// A do-site inside a handler rule body: resuming it yields the *rule's* tail (`y%7`), not the
// tail of the enclosing function, which is the run's result (`t%14`).
// def c(): Int32 = 1
// def foo() = run { MyEff.inc(c) } with handler MyEff {
//     def inc(f, k) = let y = MyEff.dec(f); y
//     def dec(f, k) = k(f)
// }
@Test
def testRuleBodyContinuationReturnsRuleTail(): Unit \ Assert =
    let p = SurfaceProgram(
        Ast.SurfaceFrag.EffDecl("MyEff",
            SurfaceOpDecl("MyEff.inc", "f" :: Nil) :: SurfaceOpDecl("MyEff.dec", "f" :: Nil) :: Nil)
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("c", Nil, Int(1)))
            :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
                Run(OpCall("MyEff.inc", Cont("cont$1$1"), Var("c") :: Nil),
                    Handler("MyEff",
                        SurfaceOpImpl("MyEff.inc", "f" :: "k" :: Nil,
                            Let("y", OpCall("MyEff.dec", Cont("cont$2$2"), Var("f") :: Nil), Var("y")))
                        :: SurfaceOpImpl("MyEff.dec", "f" :: "k" :: Nil,
                            Call(Var("k"), Var("f") :: Nil)) :: Nil)))) :: Nil);
    let facts = collectFactsProgram(Anf.program(p));
    Assert.assertTrue(List.exists(x -> x == Fact.Ret("y%7", "cont$2$2"), facts));
    Assert.assertFalse(List.exists(x -> x == Fact.Ret("t%14", "cont$2$2"), facts))

// The do-site sits in a callee of the handled computation (`get`). Resuming runs the rest
// of `get` *and* the rest of the thunk, so the resumption's value is the run's value
// `give` -- not only `get`'s own tail. (deepResumeProgram is defined in TestHmcfa.flix.)
@Test
def testPosFunResumeReturnsRunValue(): Unit \ Assert =
    let res = solver(Anf.program(deepResumeProgram()));
    Assert.assertTrue(pt(res, "give%2", "r"))
