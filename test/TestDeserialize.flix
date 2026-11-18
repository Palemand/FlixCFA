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
