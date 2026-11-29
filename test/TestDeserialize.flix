use Ast.SurfaceExpr.{Let, LocalDef, Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse,
                     OpCall, Run, Handler}
use Ast.Cont.Cont
use Ast.SurfaceOpDecl.SurfaceOpDecl
use Ast.SurfaceOpImpl.SurfaceOpImpl
use Ast.{BinOp, UnOp}
use Ast.SurfaceProgram.SurfaceProgram
use Ast.SurfaceFunDecl.SurfaceFunDecl
use Result.{Ok, Err}

// A minimal dump of `def add(x: Int32, y: Int32): Int32 = x + y`
// (operator applications arrive as ApplySig with target "Add.add").
@Test
def testDeserializeSmall(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"add\",\"loc\":{\"start\":[1,5],\"end\":[1,8]},\"annotations\":[],\"modifiers\":[],\"tparams\":[],\"fparams\":[{\"sym\":\"x$1\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[1,9],\"end\":[1,10]}},{\"sym\":\"y$2\",\"name\":\"y\",\"type\":\"Int32\",\"loc\":{\"start\":[1,12],\"end\":[1,13]}}],\"retType\":\"Int32\",\"eff\":\"Pure\",\"scheme\":\"s\",\"body\":{\"kind\":\"ApplySig\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,24],\"end\":[1,29]},\"target\":\"Add.add\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,24],\"end\":[1,25]},\"sym\":\"x$1\",\"name\":\"x\"},{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,28],\"end\":[1,29]},\"sym\":\"y$2\",\"name\":\"y\"}],\"traitTypeArg\":\"Int32\",\"typeArgs\":[],\"instType\":\"i\",\"pos\":\"NonTail\"}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("add",
                    "x$1" :: "y$2" :: Nil,
                    Binary(Var("x$1"), BinOp.Add, Var("y$2")))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// Nullary defs get a synthetic `_unit$...` parameter in the dump; it must be dropped.
@Test
def testDeserializeDropsUnitParam(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"entry\",\"fparams\":[{\"sym\":\"_unit$7\",\"name\":\"_unit$7\",\"type\":\"Unit\",\"loc\":{\"start\":[1,1],\"end\":[1,2]}}],\"body\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,1],\"end\":[1,2]},\"value\":\"3i32\"}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("entry", Nil, Int(3))) :: Nil);
            Assert.assertEq({expected = expected}, p)
    }

// Unsupported constructs must produce a readable error, not a crash.
@Test
def testDeserializeUnsupported(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"f\",\"fparams\":[],\"body\":{\"kind\":\"Match\",\"loc\":{\"start\":[1,1],\"end\":[1,2]},\"scrutinee\":{\"kind\":\"Cst\",\"type\":\"Unit\",\"value\":\"()\"},\"rules\":[]}}]}";
    match Deserialize.programFromJsonString(json) {
        case Ok(_)  => Assert.assertTrueWithMsg(false, "expected Err for Match")
        case Err(e) => Assert.assertTrue(String.contains({substr = "Match"}, e))
    }

// `let f = foo;` is eta-expanded by the compiler into a synthetic
// `arg0 -> foo(arg0)` lambda; the deserializer must collapse it back to
// `let f = foo;` (a plain Var), not keep the lambda wrapper.
// JSON below is the real dump of `def useF(): Int32 = let f = foo; f(3)`.
@Test
def testDeserializeLetDefReference(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"useF\",\"fparams\":[{\"sym\":\"_unit$1\",\"name\":\"_unit$1\",\"type\":\"Unit\",\"loc\":{\"start\":[1,1],\"end\":[1,2]}}],\"body\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,5],\"end\":[7,9]},\"bnd\":{\"sym\":\"f$4502\",\"name\":\"f\",\"type\":\"Int32 -> Int32\",\"loc\":{\"start\":[6,9],\"end\":[6,10]}},\"value\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"fparam\":{\"sym\":\"arg0$61891$61892\",\"name\":\"arg0$61891\",\"type\":\"Int32\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true}},\"body\":{\"kind\":\"ApplyDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"target\":\"foo\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"sym\":\"arg0$61891$61892\",\"name\":\"arg0$61891\"}],\"typeArgs\":[],\"instType\":\"Int32 -> Int32\",\"pos\":\"NonTail\"}},\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,5],\"end\":[7,9]},\"fun\":{\"kind\":\"Var\",\"type\":\"Int32 -> Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,5],\"end\":[7,6]},\"sym\":\"f$4502\",\"name\":\"f\"},\"arg\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,7],\"end\":[7,8]},\"value\":\"3i32\"},\"pos\":\"OtherTail\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("useF", Nil,
                    Let("f$4502", Var("foo"),
                        Call(Var("f$4502"), Int(3) :: Nil)))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// Multi-arg: `let f = add;` dumps as nested synthetic lambdas
// `arg0 -> arg1 -> add(arg0, arg1)` and must collapse to `Var("add")` too.
@Test
def testDeserializeLetDefReferenceCurried(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"useF\",\"fparams\":[{\"sym\":\"_unit$1\",\"name\":\"_unit$1\",\"type\":\"Unit\",\"loc\":{\"start\":[1,1],\"end\":[1,2]}}],\"body\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,5],\"end\":[7,10]},\"bnd\":{\"sym\":\"f$4502\",\"name\":\"f\",\"type\":\"Int32 -> (Int32 -> Int32)\",\"loc\":{\"start\":[6,9],\"end\":[6,10]}},\"value\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> (Int32 -> Int32)\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"fparam\":{\"sym\":\"arg0$61831$61832\",\"name\":\"arg0$61831\",\"type\":\"Int32\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true}},\"body\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"fparam\":{\"sym\":\"arg1$61834$61835\",\"name\":\"arg1$61834\",\"type\":\"Int32\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true}},\"body\":{\"kind\":\"ApplyDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"target\":\"add\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"sym\":\"arg0$61831$61832\",\"name\":\"arg0$61831\"},{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,16],\"synthetic\":true},\"sym\":\"arg1$61834$61835\",\"name\":\"arg1$61834\"}],\"typeArgs\":[],\"instType\":\"Int32 -> (Int32 -> Int32)\",\"pos\":\"NonTail\"}}},\"body\":{\"kind\":\"Var\",\"type\":\"Int32 -> (Int32 -> Int32)\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,5],\"end\":[7,6]},\"sym\":\"f$4502\",\"name\":\"f\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("useF", Nil,
                    Let("f$4502", Var("add"), Var("f$4502")))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// A user-written `x -> foo(x)` has no synthetic fparam/call locs and must
// stay a Lambda (the Lambda loc alone being synthetic is NOT a signal).
@Test
def testDeserializeKeepsUserLambda(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"useH\",\"fparams\":[{\"sym\":\"_unit$1\",\"name\":\"_unit$1\",\"type\":\"Unit\",\"loc\":{\"start\":[1,1],\"end\":[1,2]}}],\"body\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[10,5],\"end\":[11,9]},\"bnd\":{\"sym\":\"h$3650\",\"name\":\"h\",\"type\":\"Int32 -> Int32\",\"loc\":{\"start\":[10,9],\"end\":[10,10]}},\"value\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[10,13],\"end\":[10,24],\"synthetic\":true},\"fparam\":{\"sym\":\"x$3654\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[10,13],\"end\":[10,14]}},\"body\":{\"kind\":\"ApplyDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[10,18],\"end\":[10,24]},\"target\":\"foo\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[10,22],\"end\":[10,23]},\"sym\":\"x$3654\",\"name\":\"x\"}],\"typeArgs\":[],\"instType\":\"Int32 -> Int32\",\"pos\":\"NonTail\"}},\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[11,5],\"end\":[11,9]},\"fun\":{\"kind\":\"Var\",\"type\":\"Int32 -> Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[11,5],\"end\":[11,6]},\"sym\":\"h$3650\",\"name\":\"h\"},\"arg\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[11,7],\"end\":[11,8]},\"value\":\"1i32\"},\"pos\":\"OtherTail\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("useH", Nil,
                    Let("h$3650",
                        Lambda(SurfaceFunDecl("lam$10$13", "x$3654" :: Nil,
                            Call(Var("foo"), Var("x$3654") :: Nil))),
                        Call(Var("h$3650"), Int(1) :: Nil)))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// End-to-end: the real dump of ../dslsample (generated with
// `java -jar ../flixWithDump.jar check --Xdump-ast` in ../dslsample).
@Test
def testDeserializeDumpFile(): Unit \ Assert + IO =
    match Deserialize.programFromJsonFile("../dslsample/build/asts/json/src/Main.flix.json") {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let SurfaceProgram(frags) = p;
            let names = List.filterMap(f -> match f {
                case Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(n, _, _)) => Some(n)
                case Ast.SurfaceFrag.EffDecl(_, _)                           => None
            }, frags);
            Assert.assertEq({expected = "add" :: "fact" :: "pick" :: "entry" :: Nil}, names);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// A `let` inside an if-branch: rejected before the two-layer AST
// ("unsupported expression kind [kind=Let ...]"), now kept in place.
// JSON below is the real dump of
//   def foo(): Int32 = if (true) { let x = 4; x } else { 2 }
@Test
def testDeserializeLetInIf(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"foo\",\"loc\":{\"start\":[1,5],\"end\":[1,8]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[],\"fparams\":[{\"sym\":\"_unit$329\",\"name\":\"_unit\",\"type\":\"Unit\",\"loc\":{\"start\":[1,8],\"end\":[1,10]}}],\"retType\":\"Int32\",\"eff\":\"Pure\",\"scheme\":\"Unit -> Int32\",\"body\":{\"kind\":\"IfThenElse\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,20],\"end\":[1,57]},\"cond\":{\"kind\":\"Cst\",\"type\":\"Bool\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,24],\"end\":[1,28]},\"value\":\"true\"},\"then\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,32],\"end\":[1,44]},\"bnd\":{\"sym\":\"x$369\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[1,36],\"end\":[1,37]}},\"value\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,40],\"end\":[1,41]},\"value\":\"4i32\"},\"body\":{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,43],\"end\":[1,44]},\"sym\":\"x$369\",\"name\":\"x\"}},\"else\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,54],\"end\":[1,55]},\"value\":\"2i32\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("foo", Nil,
                    IfThenElse(Bool(true),
                        Let("x$369", Int(4), Var("x$369")),
                        Int(2)))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// A recursive local def; `ApplyLocalDef` targets are the binder sym (`g$373`).
// JSON below is the real dump of
//   def m(): Int32 = {
//       def g(n: Int32): Int32 = if (n <= 0) 0 else g(n - 1);
//       g(3)
//   }
@Test
def testDeserializeLocalDef(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"m\",\"loc\":{\"start\":[3,5],\"end\":[3,6]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[],\"fparams\":[{\"sym\":\"_unit$371\",\"name\":\"_unit\",\"type\":\"Unit\",\"loc\":{\"start\":[3,6],\"end\":[3,8]}}],\"retType\":\"Int32\",\"eff\":\"Pure\",\"scheme\":\"Unit -> Int32\",\"body\":{\"kind\":\"LocalDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,5],\"end\":[5,9]},\"bnd\":{\"sym\":\"g$373\",\"name\":\"g\",\"type\":\"Int32 -> Int32\",\"loc\":{\"start\":[4,9],\"end\":[4,10]}},\"annotations\":[],\"fparams\":[{\"sym\":\"n$376\",\"name\":\"n\",\"type\":\"Int32\",\"loc\":{\"start\":[4,11],\"end\":[4,19]}}],\"defBody\":{\"kind\":\"Ascribe\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,30],\"end\":[4,57]},\"exp\":{\"kind\":\"IfThenElse\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,30],\"end\":[4,57]},\"cond\":{\"kind\":\"ApplySig\",\"type\":\"Bool\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,34],\"end\":[4,40]},\"target\":\"Order.lessEqual\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,34],\"end\":[4,35]},\"sym\":\"n$376\",\"name\":\"n\"},{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,39],\"end\":[4,40]},\"value\":\"0i32\"}],\"traitTypeArg\":\"Int32\",\"typeArgs\":[],\"instType\":\"Int32 -> (Int32 -> Bool)\",\"pos\":\"NonTail\"},\"then\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,42],\"end\":[4,43]},\"value\":\"0i32\"},\"else\":{\"kind\":\"ApplyLocalDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,49],\"end\":[4,57]},\"target\":\"g$373\",\"args\":[{\"kind\":\"ApplySig\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,51],\"end\":[4,56]},\"target\":\"Sub.sub\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,51],\"end\":[4,52]},\"sym\":\"n$376\",\"name\":\"n\"},{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[4,55],\"end\":[4,56]},\"value\":\"1i32\"}],\"traitTypeArg\":\"Int32\",\"typeArgs\":[],\"instType\":\"Int32 -> (Int32 -> Int32)\",\"pos\":\"NonTail\"}],\"arrowType\":\"Int32 -> Int32\",\"pos\":\"SelfTail\"}},\"expectedType\":\"Int32\",\"expectedEff\":null},\"body\":{\"kind\":\"ApplyLocalDef\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[5,5],\"end\":[5,9]},\"target\":\"g$373\",\"args\":[{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[5,7],\"end\":[5,8]},\"value\":\"3i32\"}],\"arrowType\":\"Int32 -> Int32\",\"pos\":\"OtherTail\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("m", Nil,
                    LocalDef("g$373", "n$376" :: Nil,
                        IfThenElse(Binary(Var("n$376"), BinOp.Le, Int(0)),
                            Int(0),
                            Call(Var("g$373"), Binary(Var("n$376"), BinOp.Sub, Int(1)) :: Nil)),
                        Call(Var("g$373"), Int(3) :: Nil)))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// A statement sequence (`Stm`) becomes nested `_stmt` lets.
// JSON below is the real dump of `def s(): Int32 = { u(); 5 }` (with `def u(): Unit = ()`).
// Note: the call to the nullary `u` carries the synthetic unit argument.
@Test
def testDeserializeStm(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"s\",\"loc\":{\"start\":[12,5],\"end\":[12,6]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[],\"fparams\":[{\"sym\":\"_unit$409\",\"name\":\"_unit\",\"type\":\"Unit\",\"loc\":{\"start\":[12,6],\"end\":[12,8]}}],\"retType\":\"Int32\",\"eff\":\"Pure\",\"scheme\":\"Unit -> Int32\",\"body\":{\"kind\":\"Stm\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[13,5],\"end\":[14,6]},\"exps\":[{\"kind\":\"ApplyDef\",\"type\":\"Unit\",\"eff\":\"Pure\",\"loc\":{\"start\":[13,5],\"end\":[13,8]},\"target\":\"u\",\"args\":[{\"kind\":\"Cst\",\"type\":\"Unit\",\"eff\":\"Pure\",\"loc\":{\"start\":[13,6],\"end\":[13,8]},\"value\":\"()\"}],\"typeArgs\":[],\"instType\":\"Unit -> Unit\",\"pos\":\"NonTail\"}],\"exp\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[14,5],\"end\":[14,6]},\"value\":\"5i32\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("s", Nil,
                    Let("_stmt", Call(Var("u"), Unit :: Nil), Int(5)))) :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// `Discard` becomes `let _stmt = e; ()`. A pure `discard` is rejected by the
// compiler, so this JSON is hand-written in the dumper's shape
// (`Discard` has a single field `exp`; see AstJsonDumper.scala).
@Test
def testDeserializeDiscard(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"d\",\"fparams\":[],\"body\":{\"kind\":\"Discard\",\"loc\":{\"start\":[1,1],\"end\":[1,2]},\"exp\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"loc\":{\"start\":[1,1],\"end\":[1,2]},\"value\":\"7i32\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("d", Nil, Let("_stmt", Int(7), Unit))) :: Nil);
            Assert.assertEq({expected = expected}, p)
    }

// Effects: declaration, handler + run, op call, and an op used as a value.
// JSON below is the real dump (dumper with "effects") of
//   eff E { def op(x: Int32): Int32 }
//   def h(f: Unit -> Int32 \ ef): Int32 \ ef - E =
//       run { f() } with handler E { def op(x, k) = k(x + 1) }
//   def g(): Int32 \ E = let o = E.op; o(E.op(1))
// The handler rule keeps the continuation `k` as its last param. `E.op` as a value is
// dumped as the compiler's eta-expansion `arg0 -> E.op(arg0)` and collapses to
// `Var("E.op")`, exactly like a def used as a value.
// (Dumps without an "effects" key, like all JSON above, still deserialize.)
@Test
def testDeserializeEffects(): Unit \ Assert =
    let json = "{\"source\":\"/tmp/claude-1000/-home-anders-Uni-progAnal-FlixCFA/0699530f-7c99-42df-b1a1-c6d59aa534bc/scratchpad/effdump/src/Main.flix\",\"effects\":[{\"name\":\"E\",\"loc\":{\"start\":[1,5],\"end\":[1,6]},\"ops\":[{\"name\":\"E.op\",\"loc\":{\"start\":[2,5],\"end\":[2,28]},\"fparams\":[{\"sym\":\"x$36895\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[2,12],\"end\":[2,20]}}],\"retType\":\"Int32\",\"eff\":\"E\"}]}],\"defs\":[{\"name\":\"h\",\"loc\":{\"start\":[5,5],\"end\":[5,6]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[{\"name\":\"ef\",\"sym\":\"ef$36923\",\"loc\":{\"start\":[5,26],\"end\":[5,28]}}],\"fparams\":[{\"sym\":\"f$36924\",\"name\":\"f\",\"type\":\"Unit -> Int32 \\\\ ef\",\"loc\":{\"start\":[5,7],\"end\":[5,28]}}],\"retType\":\"Int32\",\"eff\":\"ef - E\",\"scheme\":\"\\u2200(ef). (Unit -> Int32 \\\\ ef) -> Int32 \\\\ ef - E\",\"body\":{\"kind\":\"RunWith\",\"type\":\"Int32\",\"eff\":\"ef & (~E)\",\"loc\":{\"start\":[6,5],\"end\":[10,6]},\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"ef\",\"loc\":{\"start\":[7,9],\"end\":[7,12],\"synthetic\":true},\"fun\":{\"kind\":\"Var\",\"type\":\"Unit -> Int32 \\\\ ef\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,9],\"end\":[7,10]},\"sym\":\"f$36924\",\"name\":\"f\"},\"arg\":{\"kind\":\"Cst\",\"type\":\"Unit\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,10],\"end\":[7,12]},\"value\":\"()\"},\"pos\":\"NonTail\"},\"handler\":{\"kind\":\"Handler\",\"type\":\"(Unit -> Int32 \\\\ ef) -> Int32 \\\\ ef & (~E)\",\"eff\":\"Pure\",\"loc\":{\"start\":[8,12],\"end\":[10,6]},\"effect\":\"E\",\"rules\":[{\"op\":\"E.op\",\"fparams\":[{\"sym\":\"x$36943\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[9,16],\"end\":[9,17]}},{\"sym\":\"k$36945\",\"name\":\"k\",\"type\":\"Int32 -> Int32 \\\\ ef & (~E)\",\"loc\":{\"start\":[9,19],\"end\":[9,20]}}],\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"ef & (~E)\",\"loc\":{\"start\":[9,24],\"end\":[9,32],\"synthetic\":true},\"fun\":{\"kind\":\"Var\",\"type\":\"Int32 -> Int32 \\\\ ef & (~E)\",\"eff\":\"Pure\",\"loc\":{\"start\":[9,24],\"end\":[9,25]},\"sym\":\"k$36945\",\"name\":\"k\"},\"arg\":{\"kind\":\"ApplySig\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[9,26],\"end\":[9,31]},\"target\":\"Add.add\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[9,26],\"end\":[9,27]},\"sym\":\"x$36943\",\"name\":\"x\"},{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[9,30],\"end\":[9,31]},\"value\":\"1i32\"}],\"traitTypeArg\":\"Int32\",\"typeArgs\":[],\"instType\":\"Int32 -> (Int32 -> Int32)\",\"pos\":\"NonTail\"},\"pos\":\"OtherTail\"},\"loc\":{\"start\":[9,9],\"end\":[9,32]}}],\"bodyType\":\"Int32\",\"bodyEff\":\"ef\",\"handledEff\":\"ef & (~E)\"}}},{\"name\":\"g\",\"loc\":{\"start\":[12,5],\"end\":[12,6]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[],\"fparams\":[{\"sym\":\"_unit$36966\",\"name\":\"_unit\",\"type\":\"Unit\",\"loc\":{\"start\":[12,6],\"end\":[12,8]}}],\"retType\":\"Int32\",\"eff\":\"E\",\"scheme\":\"Unit -> Int32 \\\\ E\",\"body\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"E + E\",\"loc\":{\"start\":[13,5],\"end\":[14,15]},\"bnd\":{\"sym\":\"o$36968\",\"name\":\"o\",\"type\":\"Int32 -> Int32 \\\\ E\",\"loc\":{\"start\":[13,9],\"end\":[13,10]}},\"value\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> Int32 \\\\ E\",\"eff\":\"Pure\",\"loc\":{\"start\":[13,13],\"end\":[13,17],\"synthetic\":true},\"fparam\":{\"sym\":\"arg0$64619$64620\",\"name\":\"arg0$64619\",\"type\":\"Int32\",\"loc\":{\"start\":[13,13],\"end\":[13,17],\"synthetic\":true}},\"body\":{\"kind\":\"ApplyOp\",\"type\":\"Int32\",\"eff\":\"E\",\"loc\":{\"start\":[13,13],\"end\":[13,17],\"synthetic\":true},\"target\":\"E.op\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[13,13],\"end\":[13,17],\"synthetic\":true},\"sym\":\"arg0$64619$64620\",\"name\":\"arg0$64619\"}],\"pos\":\"NonTail\"}},\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"E + E\",\"loc\":{\"start\":[14,5],\"end\":[14,15],\"synthetic\":true},\"fun\":{\"kind\":\"Var\",\"type\":\"Int32 -> Int32 \\\\ E\",\"eff\":\"Pure\",\"loc\":{\"start\":[14,5],\"end\":[14,6]},\"sym\":\"o$36968\",\"name\":\"o\"},\"arg\":{\"kind\":\"ApplyOp\",\"type\":\"Int32\",\"eff\":\"E\",\"loc\":{\"start\":[14,7],\"end\":[14,14]},\"target\":\"E.op\",\"args\":[{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[14,12],\"end\":[14,13]},\"value\":\"1i32\"}],\"pos\":\"NonTail\"},\"pos\":\"OtherTail\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.EffDecl("E", SurfaceOpDecl("E.op", "x$36895" :: Nil) :: Nil)
                :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("h", "f$36924" :: Nil,
                    Run(Call(Var("f$36924"), Unit :: Nil),
                        Handler("E",
                            SurfaceOpImpl("E.op", "x$36943" :: "k$36945" :: Nil,
                                Call(Var("k$36945"), Binary(Var("x$36943"), BinOp.Add, Int(1)) :: Nil)) :: Nil))))
                :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("g", Nil,
                    Let("o$36968", Var("E.op"),
                        Call(Var("o$36968"), OpCall("E.op", Cont("cont$14$7"), Int(1) :: Nil) :: Nil))))
                :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }

// A user-written `x -> E.op(x)` has non-synthetic fparam/call locs and must stay a
// Lambda around the op call (only the compiler's eta-expansion collapses to a Var).
// JSON below is the real dump of
//   eff E { def op(x: Int32): Int32 }
//   def u(): Int32 \ E = let o = x -> E.op(x); o(1)
@Test
def testDeserializeOpValueUserLambda(): Unit \ Assert =
    let json = "{\"source\":\"/tmp/claude-1000/-home-anders-Uni-progAnal-FlixCFA/0699530f-7c99-42df-b1a1-c6d59aa534bc/scratchpad/opdump/src/Main.flix\",\"effects\":[{\"name\":\"E\",\"loc\":{\"start\":[1,5],\"end\":[1,6]},\"ops\":[{\"name\":\"E.op\",\"loc\":{\"start\":[2,5],\"end\":[2,28]},\"fparams\":[{\"sym\":\"x$50008\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[2,12],\"end\":[2,20]}}],\"retType\":\"Int32\",\"eff\":\"E\"}]}],\"defs\":[{\"name\":\"u\",\"loc\":{\"start\":[5,5],\"end\":[5,6]},\"annotations\":[],\"modifiers\":[\"Public\"],\"tparams\":[],\"fparams\":[{\"sym\":\"_unit$50016\",\"name\":\"_unit\",\"type\":\"Unit\",\"loc\":{\"start\":[5,6],\"end\":[5,8]}}],\"retType\":\"Int32\",\"eff\":\"E\",\"scheme\":\"Unit -> Int32 \\\\ E\",\"body\":{\"kind\":\"Let\",\"type\":\"Int32\",\"eff\":\"E\",\"loc\":{\"start\":[6,5],\"end\":[7,9]},\"bnd\":{\"sym\":\"o$50020\",\"name\":\"o\",\"type\":\"Int32 -> Int32 \\\\ E\",\"loc\":{\"start\":[6,9],\"end\":[6,10]}},\"value\":{\"kind\":\"Lambda\",\"type\":\"Int32 -> Int32 \\\\ E\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,13],\"end\":[6,25],\"synthetic\":true},\"fparam\":{\"sym\":\"x$50022\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[6,13],\"end\":[6,14]}},\"body\":{\"kind\":\"ApplyOp\",\"type\":\"Int32\",\"eff\":\"E\",\"loc\":{\"start\":[6,18],\"end\":[6,25]},\"target\":\"E.op\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[6,23],\"end\":[6,24]},\"sym\":\"x$50022\",\"name\":\"x\"}],\"pos\":\"NonTail\"}},\"body\":{\"kind\":\"ApplyClo\",\"type\":\"Int32\",\"eff\":\"E\",\"loc\":{\"start\":[7,5],\"end\":[7,9],\"synthetic\":true},\"fun\":{\"kind\":\"Var\",\"type\":\"Int32 -> Int32 \\\\ E\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,5],\"end\":[7,6]},\"sym\":\"o$50020\",\"name\":\"o\"},\"arg\":{\"kind\":\"Cst\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[7,7],\"end\":[7,8]},\"value\":\"1i32\"},\"pos\":\"OtherTail\"}}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = SurfaceProgram(
                Ast.SurfaceFrag.EffDecl("E", SurfaceOpDecl("E.op", "x$50008" :: Nil) :: Nil)
                :: Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl("u", Nil,
                    Let("o$50020",
                        Lambda(SurfaceFunDecl("lam$6$13", "x$50022" :: Nil,
                            OpCall("E.op", Cont("cont$6$18"), Var("x$50022") :: Nil))),
                        Call(Var("o$50020"), Int(1) :: Nil))))
                :: Nil);
            Assert.assertEq({expected = expected}, p);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }
