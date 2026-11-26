# FlixCFA — AST, JSON deserializer, ANF: working plan

> Status: sections 0, 1, 2 are implemented and tested — 11/11 tests pass with
> `java -jar ../flixWithDump.jar test`.
> - `src/Ast.flix` (Fragment payload fix + derived Eq/Order/ToString)
> - `src/Anf.flix` + `test/TestAnf.flix`
> - `src/Deserialize.flix` + `test/TestDeserialize.flix` (incl. end-to-end test reading
>   `../dslsample/build/asts/json/src/Main.flix.json`, generated via
>   `cd ../dslsample && java -jar ../flixWithDump.jar check --Xdump-ast`)
> Note: `flix.toml` was set to `flix = "0.79.0"` because the available compiler jar
> (`../flixWithDump.jar`) is Flix 0.79.0. Flix 0.79 gotchas hit while implementing:
> no `[...]` list literals (use `x :: Nil`), `Map.empty`/`Set.empty` are defs (`Map.empty()`),
> sugar-enum tags are imported via `use Ast.Program.Program`, `Assert.assertEq` takes a record
> first argument: `Assert.assertEq({expected = x}, y)`, `Fs.FsLayer` is not `pub` (file reading
> goes through Java interop: `Files.readAllBytes(Paths.get(path))`), and Flix `if` syntax is
> `if (c) a else b` (no `then`). Also: in the 0.79 TypedAst, arithmetic/comparison operators
> dump as `ApplySig` with trait targets (`"Add.add"`, `"Order.lessEqual"`, `"Eq.eq"`, ...),
> while bool `and`/`or`/`not` dump as `Binary`/`Unary` with `"BoolOp.*"` names — the
> deserializer handles both forms.

Goal: flow-insensitive CFA for a subset of Flix (no heap, no effects yet, no traits),
with constraints generated from a DSL AST and solved by Flix's Datalog engine.

Pipeline: `java -jar ../flixWithDump.jar --Xdump-ast` (in the analyzed project)
→ `build/asts/json/**.json` → `Deserialize.programFromJsonFile` → `Ast.Program`
→ `Anf.program` → Datalog facts → solver.

## 0. Current DSL AST (`src/Ast.flix`)

```flix
mod Ast {
    pub enum Program (List[Fragment])

    pub enum Fragment {
        case FunDecl
        //no effects yet!
    }

    pub enum FunDecl (String, Fun)

    pub enum Fun (List[String], List[Statement], Expr)

    pub enum Statement {
        case LetStm (Let)
        case FunDeclStm (FunDecl)
    }

    pub enum Let (String, Expr)

    pub enum Expr {
        //values
        case Int (Int32)
        case Bool (Bool)
        case Var (String)
        case Unit
        case Lambda (Fun)

        //compounds
        case Unary (UnOp, Expr)
        case Binary (Expr, BinOp, Expr)
        case Call (Expr, List[Expr])
        case IfThenElse (Expr, Expr, Expr)
    }

    pub enum UnOp {
        case Not, Neg
    }
    pub enum BinOp {
        case Add, Sub, Mul, Div
        case Le, Lt, Ge, Gt, Eq, Neq
        case And, Or
    }
}
```

Immediate fixes before anything builds on it:

1. `Fragment { case FunDecl }` is a **nullary tag** — it cannot carry a `FunDecl`.
   Must be `case FunDecl(FunDecl)`, otherwise `Program(List[Fragment])` can hold no function.
2. Derive `Eq, Order, ToString` on all `Ast` enums (needed for tests and debugging).

## 1. JSON deserializer: compiler dump → DSL AST

### 1.1 Where the dump comes from (in `../CFAFlix`)

- Flag: `Main.scala:822` (`opt[Unit]("Xdump-ast")`) → `Options.xdumpast` → `Flix.scala:553-555`
  calls `AstJsonDumper.run(afterDependencies)`.
- So the dump is the **TypedAst after the Dependencies phase**: post-typer and post-PatMatch
  (so `match` is already lowered to `if`), and only defs whose source origin `isUser`.
- Dumper: `main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala`.
  Writes one file per user source at `build/asts/json/<cwd-relative source path>.json`
  (`CompilerConstants.AstDirectory = ./build/asts/`, `CompilerConstants.scala:19`).
- Real sample: `../build/asts/json/testflix/src/Main.flix.json`.

### 1.2 Wire format

- Top level: `{"source": "testflix/src/Main.flix", "defs": [ ... ]}`
- Def: `name`, `loc`, `annotations`, `modifiers`, `tparams`, `fparams` (each `{sym, name, type, loc}`),
  `retType`, `eff`, `scheme`, `body`.
- Every expr node (`visitExp`): `kind` (= `TypedAst.Expr` case name via `productPrefix`),
  `type`, `eff`, `loc {start:[line,col], end:[line,col], "synthetic": true?}`, plus per-case fields.
- **Vars and binders carry `sym` = `"name$id"`** (e.g. `"src$47288"`), unique per binding.
  Use `sym` as the DSL variable name → alpha-renaming for free.
- Constants (`Cst`): `value` is `FormatConstant` output — **Int32 is `"42i32"` (suffix!)**,
  Bool `"true"`/`"false"`, Unit `"()"`. Choose the DSL case from the node's `type` field,
  then parse/strip the suffix from `value`.
- Ops: `Unary`/`Binary` carry `op` like `"Int32Op.Add"`, `"BoolOp.And"` (derived from the
  `SemanticOp` class name, `$`→`.`). Map via lookup table; the prefix disambiguates
  `BoolOp.And` from bitwise `Int32Op.And`.

### 1.3 Mapping: dump node → DSL AST

| Dump kind | Fields | DSL |
|---|---|---|
| `Cst` | `type` + `value` | `Int` / `Bool` / `Unit` (per `type`; reject Str/Char/floats) |
| `Var` | `sym` | `Var(sym)` |
| `Lambda` | `fparam`, `body` | flatten curried nested `Lambda`s → `Lambda(Fun(params, stmts, tail))` |
| `ApplyClo` | `fun`, `arg` | flatten curried chain → `Call(f, [a1, a2, …])` |
| `ApplyDef` / `ApplyLocalDef` | `target`, `args` | `Call(Var(target), args)` (`|>` appears as an `ApplyDef` target — fine) |
| `ApplyOp` | — | **reject** (effect ops like `Eff.get()`; no effects yet) |
| `Unary` / `Binary` | `op`, … | op lookup table |
| `Let` | `bnd`, `value`, `body` | `LetStm` + recurse into `body` (since the two-layer AST: `SurfaceExpr.Let(bnd.sym, value, body)`, any position) |
| `LocalDef` | `bnd`, `fparams`, `defBody`, `body` | `FunDeclStm(FunDecl(bnd.sym, Fun(…)))` + recurse into `body` (now: `SurfaceExpr.LocalDef(bnd.sym, params, defBody, body)`) |
| `IfThenElse` | `cond`, `then`, `else` | `IfThenElse` |
| `Stm` / `Discard` | `exps`,`exp` / `exp` | `let _stmt = e; …` unit-lets (now nested `SurfaceExpr.Let("_stmt", …)`) |
| anything else (Tag, Tuple, records, arrays, fixpoint, handlers, channels, Java interop, casts…) | — | `Err("unsupported kind … at loc …")` |

> Superseded (2026-11-26, `.agents/TWO-LAYER-AST.md`): the deserializer now produces
> the surface AST `Ast.SurfaceProgram` and `flattenBody` is gone; flattening happens in
> `Anf.program`. The paragraph below describes the original design.

The `Let`/`LocalDef` recursion is one function
`flattenBody: Json -> Result[String, (List[Statement], Expr)]` — it produces the
statement-list + tail shape directly. Def level: `defs[]` →
`Fragment.FunDecl(FunDecl(name, Fun(paramSyms, stmts, tail)))`.

### 1.4 Code layout inside FlixCFA (no compiler changes)

- New `src/Deserialize.flix` (`mod Deserialize`):
  - `pub def programFromJsonFile(path: String): Result[String, Ast.Program] \ IO`
  - `pub def programFromJson(j: Util.Json.Json): Result[String, Ast.Program]` (pure, testable)
  - internals: `defFromJson`, `exprFromJson`, `flattenBody`, `fparamsOf`, `opFromString`,
    small `getStr/getArr/getObj` helpers — all in `Result[String, a]`, errors carry `kind` + `loc`.
- **No new dependency, no hand-rolled parser**: Flix 0.80 stdlib has
  `Util.Json.parse: String -> Result[JsonError, Json]` with
  `Json = JObject(Map[String, Json]) | JArray(Vector[Json]) | JString | JNumber(BigDecimal) | JBool | JNull`
  plus `FromJson.getAtKey` / `decodeAtKey` helpers
  (`main/src/library/Util/Json.flix:57`, `Util/Json/FromJson.flix`). `flix.toml` untouched.
- File reading via stdlib Fs layer: `Fs.FsLayer.read(path): Result[IoError, String] \ IO`
  (`main/src/library/Fs/FsLayer.flix:201`); confirm exact callable entry at implementation time.

### 1.5 Edge cases (all observed in the real sample)

- Nullary defs get a synthetic unit param: `def main(): Unit` has fparam `_unit$60353`
  → filter fparams whose `name` starts with `_unit$`.
- Curried `ApplyClo` / `Lambda` chains → flatten (a 2-arg lambda is `Lambda(Lambda(body))`).
- `Stm`/`Discard` → unit-lets (default), or error — decided: unit-lets.
- `ApplyOp`, handlers, tags, tuples, fixpoint, etc. → `Err` naming kind + loc.
- Multiple user files → one `Program` per JSON file (default); merge `defs` if a single program is wanted.
- Stdlib JSON parser caps nesting at `maxDepth = 128` (`Util/Json.flix`) — fine at test scale.
- `type`/`eff`/`scheme` are ignored (untyped analysis); `loc` kept only for error messages.

### 1.6 Tests

Derive `Eq` on the `Ast` enums; add a small in-subset Flix source, dump it with the jar, and
assert `programFromJsonFile(...)` equals a hand-written expected `Ast.Program`; negative tests
(program using `Eff.get()` or a tuple) must return `Err` mentioning the kind.

## 2. ANF normalization phase (`src/Anf.flix`)

Purpose: after deserialization the DSL AST is *not* ANF (let-rhs arbitrary, names possibly
shadowed in hand-written ASTs — compiler syms are already unique). ANF gives us the uniform
shape the CFG builder and the Datalog fact generator want.

### 2.1 Invariants after `Anf.program`

1. **Every binder is globally unique** (alpha-renaming): binders renamed to `<orig>%<n>`,
   temporaries `t%<n>`, with a single counter — so compiler syms (`x$123`) and hand-written
   names can never collide or shadow.
2. Every `Fun` body is `List[Statement]` + **atomic tail** — atomic = `Int | Bool | Var | Unit | Lambda`.
3. Every `LetStm` rhs is **simple**: atomic, or `Unary | Binary | Call | IfThenElse` whose
   immediate subexpressions are all atomic.

### 2.2 Algorithm (pure; state = `(counter, env: Map[String, String])` threaded explicitly)

```flix
mod Anf {
    pub def program(p: Ast.Program): Ast.Program
    def anfFun(env: Env, f: Ast.Fun): (Ast.Fun, Env)
    def anfStmts(env: Env, stmts: List[Ast.Statement], tail: Ast.Expr): (List[Ast.Statement], Ast.Expr, Env)
    def anfExpr(env: Env, e: Ast.Expr): (List[Ast.Let], Ast.Expr, Env)  // returned Expr is atomic
    def isAtomic(e: Ast.Expr): Bool
    pub def isAnf(p: Ast.Program): Bool   // validator, used by tests
}
```

Rules for `anfExpr` (each returns lets + **atomic** tail):

- `Int / Bool / Unit` → `([], e, env)`
- `Var(x)` → `([], Var(env[x]), env)`
- `Lambda(fun)` → `([], Lambda(anfFun(env, fun).fst), env)` (lambda is atomic; body normalized recursively)
- `Unary(op, e)` → `(ss, t, env₁) = anfExpr(env, e)`; emit `ss ++ [Let(t%n, Unary(op, t))]`, tail `Var(t%n)`
- `Binary(op, a, b)` → anfExpr both operands (atomic tails `a'`, `b'`); emit `Let(t%n, Binary(op, a', b'))`, tail `Var(t%n)`
- `Call(f, args)` → anfExpr on `f` and each arg (atomic tails); emit `Let(t%n, Call(f', args'))`, tail `Var(t%n)`
- `IfThenElse(c, t, e)` → anfExpr on cond and both branches (each yields an atomic tail);
  emit `cs ++ ts ++ es ++ [Let(t%n, IfThenElse(c', t', e'))]`, tail `Var(t%n)`

`anfStmts` folds left over statements, threading env:

- `LetStm(Let(x, e))` → `(ss, t, env₁) = anfExpr(env, e)`; emit `ss ++ [LetStm(Let(x', t))]` with `x'` fresh, env extended
- `FunDeclStm(FunDecl(name, fun))` → fresh `name'`; `anfFun(env + name ↦ name', fun)`; emit the statement

then `anfExpr` on the body tail. `anfFun` freshens the params, extends env, and runs `anfStmts`.

Implementation choice: thread `(counter, env)` explicitly through the recursion (pure, no
effects — matches the project's no-effects spirit, and trivially testable). A `region` +
`MutMap` version is an acceptable alternative if threading gets noisy.

### 2.3 Why this shape pays off

- CFG builder: one node per statement; `IfThenElse` rhs → branch/join; `Call` rhs → call/return edges.
- Datalog fact generation: one local rule per syntactic form; unique names key `VVal(x, v)` directly.
- Alpha-renaming inside ANF makes the shadowing problem impossible by construction.

### 2.4 Tests

- small AST in → exact expected ANF AST out
- shadowing case (`let x = 1; let x = 2; x`) → distinct binder names
- `isAnf` true on output, false on input; binder-uniqueness check across the whole program

## 3. Prompt history (verbatim user prompts)

AST code blocks are labeled v1/v2/v3 and quoted in full at first occurrence; repeats are abbreviated.

### Prompt 1

> We are doing a project on flow insensitive CFA for a subset of the Flix Progrmaming langauge. (No heap, no effects YET, no traits)
>
> Does this make sense as an initial AST to later use Flix's datalog engine to make and solve constraints on?
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix
>
> ````
> AST v1:
> mod Ast {
>     pub enum Program (List[Fragment])
>     pub enum Fragment { case FunDecl }
>     pub enum FunDecl (String, List[Let], Expr)
>     pub enum Let (String, Expr)
>     pub enum Expr {
>         case Int (Int32)
>         case Bool (Bool)
>         case Val (String)
>         case Unary (UnOp, Expr)
>         case Binary (Expr, BinOp, Expr)
>         case FDeclExpr (FunDecl)
>         case Call (Expr, List[Expr])
>         case LetExpr (Let, Expr)
>         case IfThenElse (Expr, Expr, Expr)
>     }
>     pub enum UnOp { case Not case Neg }
>     pub enum BinOp {
>         case Add case Sub case Mul case Div
>         case Le case Lt case Ge case Gt case Eq
>     }
> }
> ````

### Prompt 2

> But if we do this with let-bindings then we have very non-interesting cfg to look at afterwards. 1 entry per function with just one node that has the whole expr.
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix — [AST v1 as in prompt 1]

### Prompt 3

> Please read it again. This is what we propose (post ANF) pass
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix — [pasted twice in the original]
>
> ````
> AST v2:
> mod Ast {
>     pub enum Program (List[Fragment])
>     pub enum Fragment { case FunDecl }
>     pub enum FunDecl (String, Int32, List[Let], Expr)
>     pub enum Statement {
>         case LetStm (Let)
>         case FunDeclStm (FunDecl)
>     }
>     pub enum Let (String, Expr)
>     pub enum Expr {
>         case Int (Int32)
>         case Bool (Bool)
>         case Var (String)
>         case Unit
>         case Lambda (Int32, List[Let], Expr)
>         case Unary (UnOp, Expr)
>         case Binary (Expr, BinOp, Expr)
>         //case FDeclExpr (FunDecl)
>         case Call (Expr, List[Expr])
>         case IfThenElse (Expr, Expr, Expr)
>     }
>     pub enum UnOp { case Not case Neg }
>     pub enum BinOp {
>         case Add case Sub case Mul case Div
>         case Le case Lt case Ge case Gt case Eq
>     }
> }
> ````

### Prompt 4

> Okay now look in ../CFAFlix. There should be the source code for the flix compiler with an added --XDump-ast parameter somewhere. Read through the rules in this ast dumper and plan how to make a JSON deserializer for that output inside this current project (not the compiler).
>
> It should give us a dsl ast for this one we have just made. PLan first!
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix — [AST v3 as in section 0 above]

### Prompt 5

> Also plan how to make the normalization phase (ANF)
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix — [AST v3 as in section 0 above]
>
> And put your plan and a copy of all our prompts into .agents/AST-ANF.md
>
> Resource: file:///home/palemand/projects/proganal/FlixCFA/src/Ast.flix — [AST v3 as in section 0 above]
