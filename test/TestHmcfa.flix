use Ast.SurfaceExpr.{Let, Var, Call, Int, Binary, Bool, IfThenElse, OpCall, Run, Handler}
use Ast.SurfaceOpDecl.SurfaceOpDecl
use Ast.SurfaceOpImpl.SurfaceOpImpl
use Ast.Cont.Cont
use Ast.SurfaceFunDecl.SurfaceFunDecl
use Ast.SurfaceProgram.SurfaceProgram
use Ast.BinOp

// ── Helpers ─────────────────────────────────────────────────────────────────

/// True if `v ∈ [[x]]` in the projected result. `x` is an exact ANF name if it contains
/// `%`, otherwise a surface name matched against its ANF renaming `x%<n>`.
def pt(res: Vector[(String, String)], v: String, x: String): Bool =
    Vector.exists(q -> fst(q) == v and isVar(snd(q), x), res)

def isVar(name: String, x: String): Bool =
    if (String.contains(substr = "%", x)) name == x
    else String.startsWith(prefix = x + "%", name)

def hm(m: Int32, h: Int32, p: Ast.SurfaceProgram): Vector[(String, String)] =
    Hmcfa.hmcfa(m, h, Anf.program(p))

def fun(name: String, params: List[String], body: Ast.SurfaceExpr): Ast.SurfaceFrag =
    Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(name, params, body))

def effDecl(name: String, ops: List[(String, List[String])]): Ast.SurfaceFrag =
    Ast.SurfaceFrag.EffDecl(name, List.map(match (o, ps) -> SurfaceOpDecl(o, ps), ops))

def incDec(): List[Ast.SurfaceFrag] =
    fun("inc", "x" :: Nil, Binary(Var("x"), BinOp.Add, Int(1)))
    :: fun("dec", "x" :: Nil, Binary(Var("x"), BinOp.Sub, Int(1))) :: Nil

// ── Programs ────────────────────────────────────────────────────────────────

// def foo(): Int32 = 42
// def bar(): Int32 = let f = foo; f(1)
def aliasProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        fun("foo", Nil, Int(42)) ::
        fun("bar", Nil, Let("f", Var("foo"), Let("r", Call(Var("f"), Int(1) :: Nil), Var("r")))) :: Nil)

// def bar(f) = f(2)
// def baz() = if (true) { let g = inc; bar(g) } else { bar(dec) }
def ifBranchProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        fun("bar", "f" :: Nil, Call(Var("f"), Int(2) :: Nil)) :: incDec() ++ (
        fun("baz", Nil,
            IfThenElse(Bool(true),
                Let("g", Var("inc"), Call(Var("bar"), Var("g") :: Nil)),
                Call(Var("bar"), Var("dec") :: Nil))) :: Nil))

// def id(x) = x
// def main() = let r1 = id(inc); let r2 = id(dec); r1
def idProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        fun("id", "y" :: Nil, Var("y")) :: incDec() ++ (
        fun("main", Nil,
            Let("r1", Call(Var("id"), Var("inc") :: Nil),
                Let("r2", Call(Var("id"), Var("dec") :: Nil), Var("r1")))) :: Nil))

// Multi-shot: the continuation of the same do-site is resumed twice with different values.
// def foo() = run { let g = E.ask(); g } with handler E {
//     def ask(k) = let f1 = k(inc); let f2 = k(dec); f1
// }
def multiShotProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        effDecl("E", ("E.ask", Nil) :: Nil) :: incDec() ++ (
        fun("foo", Nil,
            Run(Let("g", OpCall("E.ask", Cont("cont$1$1"), Nil), Var("g")),
                Handler("E", SurfaceOpImpl("E.ask", "k" :: Nil,
                    Let("f1", Call(Var("k"), Var("inc") :: Nil),
                        Let("f2", Call(Var("k"), Var("dec") :: Nil), Var("f1")))) :: Nil))) :: Nil))

// The do-site sits in a callee: resuming runs the rest of `get` *and* the rest of the
// thunk, so the resumption's value is the thunk's tail `give`.
// def give(u) = 1
// def get(u) = E.ask()
// def foo() = run { let g = get(1); give } with handler E { def ask(k) = let r = k(inc); r }
def deepResumeProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        effDecl("E", ("E.ask", Nil) :: Nil) :: incDec() ++ (
        fun("give", "u" :: Nil, Int(1)) ::
        fun("get", "u" :: Nil, OpCall("E.ask", Cont("cont$1$1"), Nil)) ::
        fun("foo", Nil,
            Run(Let("g", Call(Var("get"), Int(1) :: Nil), Var("give")),
                Handler("E", SurfaceOpImpl("E.ask", "k" :: Nil,
                    Let("r", Call(Var("k"), Var("inc") :: Nil), Var("r"))) :: Nil))) :: Nil))

// Nested handlers: the inner handler does not handle `E.ask`, so the operation passes
// through it (capture-op) and the inner handler is reinstalled on resumption.
// def foo() = run { run { let g = E.ask(); g } with handler F { def other(k) = 0 } }
//             with handler E { def ask(k) = let r = k(inc); r }
def nestedProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        effDecl("E", ("E.ask", Nil) :: Nil) ::
        effDecl("F", ("F.other", Nil) :: Nil) :: incDec() ++ (
        fun("foo", Nil,
            Run(Run(Let("g", OpCall("E.ask", Cont("cont$1$1"), Nil), Var("g")),
                    Handler("F", SurfaceOpImpl("F.other", "k" :: Nil, Int(0)) :: Nil)),
                Handler("E", SurfaceOpImpl("E.ask", "k" :: Nil,
                    Let("r", Call(Var("k"), Var("inc") :: Nil), Var("r"))) :: Nil))) :: Nil))

// def bare() = E.ask()   -- no handler anywhere
def unhandledProgram(): Ast.SurfaceProgram =
    SurfaceProgram(
        effDecl("E", ("E.ask", Nil) :: Nil) ::
        fun("bare", Nil, OpCall("E.ask", Cont("cont$1$1"), Nil)) :: Nil)

// ── Basic flows at H(0, 0) agree with the 0-CFA tests ───────────────────────

@Test
def testHmcfaLetAliasOrder(): Unit \ Assert =
    let res = hm(0, 0, aliasProgram());
    Assert.assertTrue(pt(res, "foo%0", "f%2"));
    Assert.assertFalse(pt(res, "f%2", "foo%0"))

@Test
def testHmcfaLetInIfBranch(): Unit \ Assert =
    let res = hm(0, 0, ifBranchProgram());
    Assert.assertTrue(pt(res, "inc%1", "g"));
    Assert.assertTrue(pt(res, "inc%1", "f"));
    Assert.assertTrue(pt(res, "dec%2", "f"))

// ANF names as in TestAnalysis: give%0, f%5, k%6, t%9 = do-site binder, t%10 = run result.
@Test
def testHmcfaOpInvocationResume(): Unit \ Assert =
    let res = hm(0, 0, opInvocationProgram(true));
    Assert.assertTrue(pt(res, "give%0", "f%5"));
    Assert.assertTrue(pt(res, "cont$2$15", "k%6"));
    Assert.assertTrue(pt(res, "give%0", "t%9"));
    Assert.assertTrue(pt(res, "give%0", "t%10"))

// t%8 = do-site binder, t%9 = run result.
@Test
def testHmcfaOpInvocationAbortive(): Unit \ Assert =
    let res = hm(0, 0, opInvocationProgram(false));
    Assert.assertTrue(pt(res, "give%0", "f%5"));
    Assert.assertTrue(pt(res, "give%0", "t%9"));
    Assert.assertFalse(pt(res, "give%0", "t%8"))

// A handler bound by a let and applied through the variable; t%7 = run result.
@Test
def testHmcfaHandlerBoundByLet(): Unit \ Assert =
    let p = SurfaceProgram(
        effDecl("MyEff", ("MyEff.inc", "x" :: Nil) :: Nil)
            :: fun("c", Nil, Int(1))
            :: fun("foo", Nil,
                Let("h", Handler("MyEff", SurfaceOpImpl("MyEff.inc", "x" :: "k" :: Nil, Int(0)) :: Nil),
                    Call(Var("h"), Ast.SurfaceExpr.Lambda(SurfaceFunDecl("th", Nil, Var("c"))) :: Nil))) :: Nil);
    let res = hm(0, 0, p);
    Assert.assertTrue(pt(res, "c%0", "t%7"))

// ── Soundness w.r.t. the 0-CFA: the projection is never larger ──────────────

def subsetOfZeroCfa(p: Ast.SurfaceProgram): Bool =
    let zero = solver(Anf.program(p));
    List.forAll(match (m, h) -> Vector.forAll(q -> Vector.memberOf(q, zero), hm(m, h, p)),
        (0, 0) :: (1, 0) :: (0, 1) :: (1, 1) :: (2, 2) :: Nil)

@Test
def testHmcfaSubsetOfZeroCfa(): Unit \ Assert =
    Assert.assertTrue(subsetOfZeroCfa(aliasProgram()));
    Assert.assertTrue(subsetOfZeroCfa(ifBranchProgram()));
    Assert.assertTrue(subsetOfZeroCfa(idProgram()));
    Assert.assertTrue(subsetOfZeroCfa(multiShotProgram()));
    Assert.assertTrue(subsetOfZeroCfa(nestedProgram()));
    Assert.assertTrue(subsetOfZeroCfa(opInvocationProgram(true)));
    Assert.assertTrue(subsetOfZeroCfa(opInvocationProgram(false)))

// ── Context sensitivity ─────────────────────────────────────────────────────

// With m = 1 the two calls of `id` get different timestamps, so `r1` only sees `inc`.
@Test
def testHmcfaCallSiteSensitivity(): Unit \ Assert =
    let res = hm(1, 0, idProgram());
    Assert.assertTrue(pt(res, "inc%1", "r1"));
    Assert.assertFalse(pt(res, "dec%2", "r1"));
    Assert.assertTrue(pt(res, "dec%2", "r2"))

// With m = 0 the two calls share the parameter address and merge.
@Test
def testHmcfaInsensitiveMerges(): Unit \ Assert =
    let res = hm(0, 0, idProgram());
    Assert.assertTrue(pt(res, "dec%2", "r1"))

// Each resumption is its own delimiter, so the two resumed computations stay apart:
// `f1` only sees `inc` and `f2` only sees `dec` (the 0-CFA merges both into both).
@Test
def testHmcfaMultiShotSeparated(): Unit \ Assert =
    let res = hm(1, 1, multiShotProgram());
    Assert.assertTrue(pt(res, "inc%0", "f1"));
    Assert.assertFalse(pt(res, "dec%1", "f1"));
    Assert.assertTrue(pt(res, "dec%1", "f2"));
    Assert.assertFalse(pt(res, "inc%0", "f2"));
    // the do-site binder sees both values, at different times
    Assert.assertTrue(pt(res, "inc%0", "g"));
    Assert.assertTrue(pt(res, "dec%1", "g"))

@Test
def testHmcfaMultiShotMergesWithoutContext(): Unit \ Assert =
    let res = hm(0, 0, multiShotProgram());
    Assert.assertTrue(pt(res, "dec%1", "f1"))

// The store is context-sensitive: at H(1, 1) the do-site binder `g` has two addresses,
// one per resumption, each holding exactly one value.
@Test
def testHmcfaMultiShotStoreAddresses(): Unit \ Assert =
    let r = Hmcfa.analyze(1, 1, Anf.program(multiShotProgram()));
    let gs = Map.filterWithKey((a, _) -> { let Hmcfa.VAddr.VAddr(x, _) = a; isVar(x, "g") }, r#store);
    Assert.assertEq(expected = 2, Map.size(gs));
    Assert.assertTrue(Map.forAll((_, ds) -> Set.size(ds) == 1, gs))

// ── Continuations ───────────────────────────────────────────────────────────

// Resuming restores the whole delimited computation: the rest of `get` and the rest of
// the thunk. The resumption therefore yields the thunk's tail `give`.
// NB: the 0-CFA misses `give ∈ [[r]]` here (it only knows `Ret(<tail of get>, cont)`), which
// is why this program is not in testHmcfaSubsetOfZeroCfa.
@Test
def testHmcfaDeepResume(): Unit \ Assert =
    let res = hm(1, 1, deepResumeProgram());
    Assert.assertTrue(pt(res, "inc%0", "g"));
    Assert.assertTrue(pt(res, "give%2", "r"))

// An operation passes through a handler that does not handle it; on resumption that
// handler is reinstalled and the value reaches the do-site and the outer rule.
@Test
def testHmcfaNestedHandlers(): Unit \ Assert =
    let r = Hmcfa.analyze(1, 1, Anf.program(nestedProgram()));
    let res = Hmcfa.projectResult(r);
    Assert.assertTrue(pt(res, "cont$1$1", "k"));
    Assert.assertTrue(pt(res, "inc%0", "g"));
    Assert.assertTrue(pt(res, "inc%0", "r"));
    Assert.assertTrue(Set.isEmpty(r#unhandled))

// Call-site -> callee: the resume site calls the continuation, named by its `cont$` label.
@Test
def testHmcfaCallees(): Unit \ Assert =
    let r = Hmcfa.analyze(1, 1, Anf.program(multiShotProgram()));
    Assert.assertTrue(Set.exists(match (_, c) -> c == "cont$1$1", r#callees));
    Assert.assertTrue(Set.exists(match (_, c) -> String.startsWith(prefix = "handler%", c), r#callees))

// ── Unhandled operations ────────────────────────────────────────────────────

@Test
def testHmcfaUnhandledOutsideRun(): Unit \ Assert =
    let r = Hmcfa.analyze(0, 0, Anf.program(unhandledProgram()));
    Assert.assertTrue(Set.memberOf("E.ask", r#unhandled))

// A rule body runs *outside* its own handler: an operation it performs is not handled by
// it. Here nothing else handles `MyEff.dec`, so it escapes.
// def foo() = run { MyEff.inc(c) } with handler MyEff {
//     def inc(f, k) = let y = MyEff.dec(f); y
//     def dec(f, k) = k(f)
// }
@Test
def testHmcfaRuleBodyOpEscapes(): Unit \ Assert =
    let p = SurfaceProgram(
        effDecl("MyEff", ("MyEff.inc", "f" :: Nil) :: ("MyEff.dec", "f" :: Nil) :: Nil)
            :: fun("c", Nil, Int(1))
            :: fun("foo", Nil,
                Run(OpCall("MyEff.inc", Cont("cont$1$1"), Var("c") :: Nil),
                    Handler("MyEff",
                        SurfaceOpImpl("MyEff.inc", "f" :: "k" :: Nil,
                            Let("y", OpCall("MyEff.dec", Cont("cont$2$2"), Var("f") :: Nil), Var("y")))
                        :: SurfaceOpImpl("MyEff.dec", "f" :: "k" :: Nil,
                            Call(Var("k"), Var("f") :: Nil)) :: Nil))) :: Nil);
    let r = Hmcfa.analyze(1, 1, Anf.program(p));
    Assert.assertTrue(Set.memberOf("MyEff.dec", r#unhandled));
    Assert.assertFalse(Set.memberOf("MyEff.inc", r#unhandled))
