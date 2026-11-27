# Plan: operations as values in the deserializer (`let f = MyEff.inc` → `Var("MyEff.inc")`)

## Context
Flix has no op-as-value expression, so the compiler eta-expands `let _f = MyEff.inc` into a
synthetic `Lambda(arg0$… -> ApplyOp(MyEff.inc, [Var arg0$…]))`; every loc in it, including the
fparam, is marked `"synthetic": true` (verified on `examples/example16.flix`). The deserializer already
collapses the same pattern for defs (`ApplyDef` / `ApplyLocalDef` → `Var(target)`), but deliberately
skipped `ApplyOp`. The user wants ops treated like functions: `Var("MyEff.inc")`. User-confirmed: use `Var`,
no new AST node.

## Change: `src/Deserialize.flix` only
- `unEtaExpand`: add `case Ok("ApplyOp") => etaExpandTarget(b, params)`. `ApplyOp` has the same
  `target` + `args` fields as `ApplyDef`, and its target is the qualified op name (`MyEff.inc`).
- No change is needed in `etaExpandTarget` / `collectEtaParams` / `allVarSyms`. Their safety checks apply as-is:
  - every fparam loc and the call loc must be synthetic, so a user-written `x -> MyEff.inc(x)` stays a lambda;
  - the args must be exactly the lambda params as `Var`s, in order, so partial applications aren't collapsed;
  - nested lambdas (multi-param ops `arg0 -> arg1 -> E.op(arg0, arg1)`) are handled by `collectEtaParams`.
- Doc comments: `unEtaExpand` / `etaExpandTarget` mention `ApplyOp`, with the example `let f = MyEff.inc` →
  `Var("MyEff.inc")`. The module header gets one line on operations as values.

Downstream (no code changes):
- ANF: `Var("MyEff.inc")` isn't in the renaming env, so it passes through unchanged (like references to free defs).
- Analysis: `let f = MyEff.inc` gives `Fact.Let(f, "MyEff.inc")`. It doesn't reach the `???` holes (it's a `Var`), but no
  value points to `MyEff.inc` yet, so calls through `f` resolve to nothing until effect facts exist.
- Your uncommitted edits (`src/Analysis.flix`, `examples/example13.flix`, `examples/example16.flix`) are left alone.

## Tests (`test/TestDeserialize.flix`)
- `testDeserializeEffects`: its JSON (a real dump) contains `let o = E.op`. Update the expected value from
  `Lambda(SurfaceFunDecl("lam$13$13", "arg0$64619$64620" :: Nil, OpCall("E.op", …)))` to `Var("E.op")`.
  Fix the comment.
- New `testDeserializeOpValueUserLambda`: a hand-trimmed copy of the dump shape where the fparam/call locs are
  **not** synthetic (a user-written `x -> E.op(x)`), which must stay a `Lambda` around `OpCall`. This mirrors
  `testDeserializeKeepsUserLambda` for defs.

## Verification
1. `java -jar flixWithDump.jar test`: everything passes except the known `testDeserializeDumpFile` (`../dslsample`).
2. Dump `examples/example16.flix` and deserialize it (scratch `Main` printing the surface AST):
   `Let("_f$…", Var("MyEff.inc"), Int(2))`.
3. Add a short "operations as values" section to `.agents/EFFECTS-DESERIALIZE-ANF.md`.
