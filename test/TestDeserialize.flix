use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse}
use Ast.Statement.{LetStm, FunDeclStm}
use Ast.{BinOp, UnOp}
use Ast.Program.Program
use Ast.FunDecl.FunDecl
use Ast.Fun.Fun
use Ast.Let.Let
use Result.{Ok, Err}

// A minimal dump of `def add(x: Int32, y: Int32): Int32 = x + y`
// (operator applications arrive as ApplySig with target "Add.add").
@Test
def testDeserializeSmall(): Unit \ Assert =
    let json = "{\"source\":\"t.flix\",\"defs\":[{\"name\":\"add\",\"loc\":{\"start\":[1,5],\"end\":[1,8]},\"annotations\":[],\"modifiers\":[],\"tparams\":[],\"fparams\":[{\"sym\":\"x$1\",\"name\":\"x\",\"type\":\"Int32\",\"loc\":{\"start\":[1,9],\"end\":[1,10]}},{\"sym\":\"y$2\",\"name\":\"y\",\"type\":\"Int32\",\"loc\":{\"start\":[1,12],\"end\":[1,13]}}],\"retType\":\"Int32\",\"eff\":\"Pure\",\"scheme\":\"s\",\"body\":{\"kind\":\"ApplySig\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,24],\"end\":[1,29]},\"target\":\"Add.add\",\"args\":[{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,24],\"end\":[1,25]},\"sym\":\"x$1\",\"name\":\"x\"},{\"kind\":\"Var\",\"type\":\"Int32\",\"eff\":\"Pure\",\"loc\":{\"start\":[1,28],\"end\":[1,29]},\"sym\":\"y$2\",\"name\":\"y\"}],\"traitTypeArg\":\"Int32\",\"typeArgs\":[],\"instType\":\"i\",\"pos\":\"NonTail\"}}]}";
    match Deserialize.programFromJsonString(json) {
        case Err(e) => Assert.assertTrueWithMsg(false, e)
        case Ok(p) =>
            let expected = Program(
                Ast.Fragment.FunDecl(FunDecl("add",
                    Fun("x$1" :: "y$2" :: Nil, Nil,
                        Binary(Var("x$1"), BinOp.Add, Var("y$2"))))) :: Nil);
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
            let expected = Program(
                Ast.Fragment.FunDecl(FunDecl("entry", Fun(Nil, Nil, Int(3)))) :: Nil);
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
            let expected = Program(
                Ast.Fragment.FunDecl(FunDecl("useF",
                    Fun(Nil,
                        LetStm(Let("f$4502", Var("foo"))) :: Nil,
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
            let expected = Program(
                Ast.Fragment.FunDecl(FunDecl("useF",
                    Fun(Nil,
                        LetStm(Let("f$4502", Var("add"))) :: Nil,
                        Var("f$4502")))) :: Nil);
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
            let expected = Program(
                Ast.Fragment.FunDecl(FunDecl("useH",
                    Fun(Nil,
                        LetStm(Let("h$3650",
                            Lambda(Fun("x$3654" :: Nil, Nil,
                                Call(Var("foo"), Var("x$3654") :: Nil))))) :: Nil,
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
            let Program(frags) = p;
            let names = List.map(f -> match f {
                case Ast.Fragment.FunDecl(FunDecl(n, _)) => n
            }, frags);
            Assert.assertEq({expected = "add" :: "fact" :: "pick" :: "entry" :: Nil}, names);
            Assert.assertTrue(Anf.isAnf(Anf.program(p)))
    }
