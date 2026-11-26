# Two-layer AST: modification log (2026-11-26)

Implements `.agents/TWO-LAYER-AST-PLAN.md` (which refines CFA-SESSION.md §4).
Branch `cfa/flow-insensitive-0cfa`, on top of `e592ceb`. Not committed.

Pipeline now:
`--Xdump-ast JSON → Deserialize → Ast.SurfaceProgram → Anf.program → Ast.Program (flat ANF) → Analysis.solver`

Decisions (user-confirmed): surface layer is `Ast.SurfaceExpr` (+ `SurfaceProgram`,
`SurfaceFunDecl`); flat layer stays in `Ast` unchanged; local defs are a surface
`LocalDef` case → `FunDeclStm`; lets in if-branches are hoisted by ANF; new
end-to-end tests use inline JSON.

## Results

| Check | Before | After |
|---|---|---|
| `java -jar flixWithDump.jar test` | 14 pass / 1 fail | **22 pass / 1 fail** |
| the failure | `testDeserializeDumpFile` (reads `../dslsample/...`, absent on this machine) | same test, same cause (pre-existing, untouched) |
| `java -jar flixWithDump.jar run` (example3) | `(inc%1, f$34391%4)`, `(dec%2, f$34391%4)` | **identical output** (baseline run in a temporary worktree of `e592ceb`) |
| let-in-if program | `ERR: unsupported expression kind [kind=Let, …]` | deserializes, `isAnf` = true, solver runs |

(CFA-SESSION.md quotes `f$30816%4`; the current `build/asts/json/examples/example3.flix.json`
was dumped later and has sym `f$34391`. Same structure.)

## Changes per file

### `src/Ast.flix`
- Finished the WIP `SurfaceExpr`: subterms are now `SurfaceExpr` (were `Expr`, i.e. not
  recursive); `Lambda` carries a `SurfaceFunDecl` (was the flat `FunDecl`); the WIP
  `case FunDecl(String, List[String], Expr)` (no continuation) became
  `case LocalDef(String, List[String], SurfaceExpr, SurfaceExpr)`; derived `Eq, Order, ToString`.
- Added `SurfaceProgram(List[SurfaceFunDecl])` and `SurfaceFunDecl(String, List[String], SurfaceExpr)`.
- Removed the stray `use Ast.FunDecl` inside `mod Ast`.
- Section comments: surface layer (top) vs. flat post-ANF layer. Flat types unchanged.

### `src/Deserialize.flix`
- Produces `Ast.SurfaceProgram` (all three `programFrom*` entry points).
- `exprFromJson` gained `Let`, `LocalDef`, `Stm`, `Discard` cases (new helpers
  `letFromJson`, `localDefFromJson`, `stmFromJson`). `let` is now accepted in any
  expression position.
  - `Stm(exps, exp)` → `Let("_stmt", e1, … Let("_stmt", en, exp))`;
    `Discard(exp)` → `Let("_stmt", e, Unit)`. Field names checked against
    `../flix/main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala`.
- `defFromJson` → `SurfaceFunDecl(name, params, body)`; `lambdaFromJson` →
  `Lambda(SurfaceFunDecl(label, params, body))`.
- Deleted `flattenBody` and `stmLets`. All other helpers are retyped `Expr` → `SurfaceExpr`
  with the logic unchanged (eta-collapse, curried apply/lambda flattening, operators).
- **Bug fix (pre-existing, found while implementing):** `paramSyms` dropped the synthetic
  unit param only when `name` started with `_unit$`. The dumper writes
  `name = sym.text` = `"_unit"`, so **in real dumps it was never dropped**. Only the
  hand-written test JSON (`"name":"_unit$7"`) matched. It now checks `sym` (always
  `_unit$<id>`). Effect: nullary defs from real dumps now have `Nil` params. Example3's
  solver output is unchanged (`baz`'s unit param had no flow).
  Remaining quirk (not changed): calls to nullary defs still carry the synthetic `()`
  argument (`Call(Var("u"), Unit :: Nil)`), so `Actual(c, …, 0)` has no matching `Formal`.
  That's harmless for the rules, since `()` is not a function.
- Module doc comment updated.

### `src/Anf.flix`
- `program: SurfaceProgram → Program`; `expr: SurfaceExpr → (List[Statement], Expr)`
  (was `(List[Let], Expr)`).
- `anfExpr` now returns `List[Statement]` (needed for `FunDeclStm` from local defs) and
  translates surface atoms tag-for-tag to flat `Expr`. New cases:
  - `Let(x, e1, e2)`: normalize `e1`, fresh `x`, normalize `e2` with `x` bound.
  - `LocalDef(g, ps, d, b)`: fresh `g` bound **before** `d` (recursive references are
    renamed), emits `FunDeclStm`, then `b`.
  - `Lambda`: label kept, params/body normalized via `anfFun`.
  - `IfThenElse`: unchanged algorithm, so branch statements (incl. surface lets) are hoisted
    before the `if`.
- New `restoreEnv`: **scoping fix**. The env used to be threaded globally, so binders
  leaked into sibling expressions (observable now that lets occur in branches:
  `if (c) { let x = 1; x } else { x }`). The env is restored on leaving a let body, a local
  def, a lambda, and each top-level def. The counter is still global, so every generated name is
  unchanged (the existing expected outputs passed without edits).
- New `anfFun` / `anfDef` / `anfDefs`. Deleted `anfStmts`, `anfStmtList`, `anfFunBody`,
  `anfFrags`, `anfFragment`. `isAtomic` / `isSimple` / `isAnf` and helpers unchanged.
- Module doc comment updated (layers, hoisting, env scoping).

### `src/Analysis.flix`, `src/Main.flix`
- No changes (they consume the unchanged flat layer; `Main` passes the deserializer result
  straight to `Anf.program`).

### Tests
- `test/TestAnf.flix`: inputs rewritten as surface ASTs (qualified `SurfaceExpr.*` tags);
  expected flat outputs unchanged. `testAnfUnary` expects `LetStm(...)` statements.
  `testAnfLambda` dropped `assertFalse(Anf.isAnf(input))` (the input is no longer a flat
  `Program`, so it doesn't type-check).
  New: `testAnfLetInIf` (hoisting), `testAnfLetScope` (no binder leak into the else-branch),
  `testAnfLocalDefRec` (recursive call renamed to `g%1`).
- `test/TestDeserialize.flix`: expected values are surface ASTs; `DumpFile` reads names from
  `SurfaceFunDecl`. New tests, with JSON pasted from a real dump (scratch project, Flix 0.79
  jar, `check --Xdump-ast`): `testDeserializeLetInIf`, `testDeserializeLocalDef`
  (confirms the `ApplyLocalDef` target equals `bnd.sym`, `g$373`), `testDeserializeStm`.
  `testDeserializeDiscard` uses hand-written JSON, because the compiler rejects a pure `discard`
  (E8956/E6736), so no real dump can be produced in the pure subset.
- `test/TestAnalysis.flix`: `testPosFunLetAliasOrder` input rewritten as surface (same
  assertions). New `testPosFunLetInIfBranch`: `inc` bound by a let inside an if-branch
  reaches `bar`'s param (`inc%1, dec%2 ∈ [[f%4]]`, `inc%1 ∈ [[g%10]]`).

### Docs
- `.agents/CFA-SESSION.md` §4 marked implemented with the deviations; §6 step 1 done.
- `.agents/AST-ANF.md` §1.3 mapping table annotated with the surface constructors, and
  `flattenBody` paragraph marked superseded.
- `.agents/TWO-LAYER-AST-PLAN.md` (the plan) and this log added.

## Open items
- `testDeserializeDumpFile` still depends on `../dslsample` (another machine's layout).
- Hoisting branch work is sound only while there are no effects; revisit for effects or a CFG.
- Synthetic `()` argument on calls to nullary defs (see Deserialize above).
