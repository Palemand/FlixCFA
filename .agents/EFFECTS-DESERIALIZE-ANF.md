# Effects in Deserialize and ANF: modification log (2026-11-27)

Implements `.agents/EFFECTS-DESERIALIZE-ANF-PLAN.md`, on top of `b0b0b61` ("Updated surface- and AST").
Not committed (neither repo).

Pipeline: `--Xdump-ast JSON (now with "effects") → Deserialize → Ast.SurfaceProgram (SurfaceFrag) → Anf.program → Ast.Program (Fragment) → Analysis`

Decisions (user-confirmed): effect declarations come from an **extended dumper**; `run { e } with h`
becomes `Call(h', [thunk])`; handler rules keep the continuation `k` as the **last param**; every new
case in Analysis is a `???` hole.

## Results

| Check | Result |
|---|---|
| `java -jar flixWithDump.jar test` | **26 pass / 1 fail** (was 22/1). The failure is the pre-existing `testDeserializeDumpFile` (`../dslsample` missing) |
| new jar vs old jar, example3 dump | identical apart from the new `"effects": []` and the compiler's sym IDs (normalized comparison). The IDs also differ between two runs of the *old* jar, so they're nondeterministic anyway |
| REPL `testing(3)`, `testing(9)` | same solver results as before (`inc%1`, `dec%2 ∈ [[f…%4]]`, …) |
| REPL `testing(14)` | deserialization and ANF succeed, then `HoleError` at `Analysis.flix:100` (the `EffDecl` hole), as intended |
| ANF of example14 | `isAnf` true; `EffDecl` passed through; the run block is `Call(Handler(MyEff, …), [Lambda(thunk%20, …)])`; `MyEff.inc` / `MyEff.dec` used as values are lambdas around `OpCall` |

## Changes per file

### `../flix/main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala` (CFAFlix repo)
- `toJson` now also groups user `root.effects` by source. It iterates the union of def-sources
  and effect-sources, and always emits `"effects"` (sorted by loc) before `"defs"`.
- New `visitEffect`: `{"name", "loc", "ops": [{"name": <qualified, e.g. E.op>, "loc", "fparams", "retType", "eff"}]}`.
- Scaladoc updated. Built with `./mill flix.assembly` (about 50s); `out/flix/assembly.dest/out.jar` was copied to
  `FlixCFA/flixWithDump.jar` (tracked in git, so it can be reverted with `git checkout flixWithDump.jar`).

### `src/Deserialize.flix`
- `programFromJson`: optional `effects` (new `optArrField`; a missing key means `[]`, so old dumps and the
  inline test JSON still work) → `SurfaceFrag.EffDecl`, then `defs` → `SurfaceFrag.SurfaceFunDecl`.
- New `effFromJson` / `opDeclFromJson`. Op params go through `paramSyms`, so nullary ops lose `_unit$…`.
- `exprFromJson`: `ApplyOp` → `OpCall(target, args)` (was an error), `Handler` → `Handler(effect,
  [SurfaceOpImpl(op, params incl. k, body)])`, and `RunWith` → `Run(body, handler)`.
- Module doc updated (top-level shape, supported kinds).

### `src/Anf.flix`
- `program` / `registerTopLevel` / `anfFrags` work over `SurfaceFrag`. `EffDecl`s are passed through unchanged
  (op names and params are not renamed, and they use no fresh names), and fragment order is kept.
- `anfExpr`: `OpCall` is a compound bound to a temp. `Handler` is an atomic value whose rules are
  normalized like functions (new `anfOpImpls`; params incl. `k` freshened, env restored per rule).
  `Run(body, h)` normalizes `h`, then mints `thunk%n`, then normalizes `body` *inside* the thunk, then binds
  `t = Call(h', [Lambda(FunDecl(thunk%n, [], …))])`.
- Validators: `isAtomic` gains `Handler`; `isSimple` gains `OpCall`; `exprAnfOk` / `tailAnfOk` check handler
  rule bodies (new `opImplAnfOk`); `fragBinders` / `fragAnfOk` accept `EffDecl`.
- Module doc updated (effects section).

### `src/Analysis.flix`
- `collectFactsFragment`: `EffDecl(_) => ???`. `collectFactsExpr`: `OpCall`, `Handler => ???`
  (both before the `case _`). Effect-free programs are unaffected.

### Tests
- All surface programs are rewrapped as `Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(…))` (lambda payloads
  unchanged). `testDeserializeDumpFile` extracts names via `filterMap` over fragments.
- New `TestAnf`: `testAnfOpCall`, `testAnfRun` (exact expected names; handler before thunk label
  before body), `testAnfEffDeclPassthrough`.
- New `TestDeserialize`: `testDeserializeEffects`, using inline JSON from the rebuilt dumper (decl, run with a
  handler, op call, op used as a value) plus an `isAnf` check after ANF. The backward-compatible path (no
  `"effects"` key) is covered by every older inline-JSON test.

## Gotchas hit
- `eff`, `handler` and `as` are Flix keywords and can't be used as variable names (renamed to
  `effName`, `hnd`, `argsE`).
- The `SurfaceFrag.SurfaceFunDecl` tag shares its name with the `SurfaceFunDecl` type/tag, and
  `EffDecl` exists in both `SurfaceFrag` and `Fragment`, so fragment tags are always written fully qualified.

## Open items
- Effect facts/rules in Analysis (the `???` holes).
- `testDeserializeDumpFile` still depends on `../dslsample`.
- `examples/example12.flix.json` / `example13` in `build/` are stale or invalid (example13 uses `MyEff`
  without declaring it, so its dump contains `Error` nodes, which are rejected).

## Follow-up (2026-11-27): operations as values

Plan: `.agents/OP-AS-VALUE-PLAN.md`. `let f = MyEff.inc` is dumped as the compiler's eta-expansion
`arg0 -> MyEff.inc(arg0)` (a synthetic `Lambda` with an `ApplyOp` body). It now collapses to
`Var("MyEff.inc")`, exactly like `let f = foo` → `Var("foo")` for defs. This was user-confirmed: `Var`, no new node.

- `src/Deserialize.flix`: `unEtaExpand` also accepts an `ApplyOp` body. The existing checks are unchanged:
  synthetic fparam and call locs, and args exactly equal to the params. So a user-written `x -> E.op(x)` stays a
  `Lambda` around `OpCall`. Doc comments are updated.
- ANF: the op name is not in the renaming env, so it passes through unchanged (`Let(_f$…%1, Var(MyEff.inc))`).
- Analysis: gives `Let(f, "MyEff.inc")`. It reaches no hole, but nothing points to `MyEff.inc` until effect facts exist.
- Tests: `testDeserializeEffects` now expects `Let("o$36968", Var("E.op"), …)`. New
  `testDeserializeOpValueUserLambda` (a real dump of `let o = x -> E.op(x)`) checks that a user lambda is kept.
  `flix test`: **27 pass / 1 fail** (the known `testDeserializeDumpFile`).
- `examples/example16.flix` now deserializes to `Let(_f$…, Var(MyEff.inc), Int(2))`.
