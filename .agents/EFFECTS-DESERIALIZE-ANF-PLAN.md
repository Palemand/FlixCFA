# Plan: effects (eff decls, handlers, op calls, run) in Deserialize and ANF

## Context
Commit `b0b0b61` extended both AST layers in `src/Ast.flix`:
- surface: `SurfaceProgram(List[SurfaceFrag])`, `SurfaceFrag = EffDecl(String, List[SurfaceOpDecl]) | SurfaceFunDecl(SurfaceFunDecl)`,
  `SurfaceExpr` + `OpCall(String, List[SurfaceExpr])`, `Run(SurfaceExpr, SurfaceExpr)`, `Handler(String, List[SurfaceOpImpl])`
- flat: `Fragment` + `EffDecl(EffDecl)`, `Expr` + `Handler(String, List[OpImpl])`, `OpCall(String, List[Expr])`, `OpImpl(String, List[String], List[Statement], Expr)`; **no `Run`**

The project no longer compiles: Deserialize, Anf, Analysis, and the tests all still assume
`SurfaceProgram(List[SurfaceFunDecl])` and the old `Expr`. Goal: the deserializer produces the
new surface AST, and ANF produces the new flat AST. `run { e } with h` is sugar for thunking, so ANF
rewrites it away.

Decisions (user-confirmed):
| Topic | Decision |
|---|---|
| Effect declarations | The dumper only writes `defs`, so **extend `AstJsonDumper.scala`** in `../flix` with an `"effects"` array and rebuild `flixWithDump.jar` |
| `run { e } with h` in ANF | `Call(h', [Lambda(FunDecl("thunk%n", [], <e's ANF>))])` |
| Handler continuation | keep `k` as the **last param** of `SurfaceOpImpl` / `OpImpl` |
| Analysis | minimal compile fix: every new case → `???` (typed hole: compiles, throws `HoleError` at runtime) |

## Dump shapes (observed in `build/asts/json/examples/example12/14.flix.json` + dumper source)
- `ApplyOp`: `{"target": "MyEff.inc", "args": [...]}`
- `Handler`: `{"effect": "MyEff", "rules": [{"op": "MyEff.inc", "fparams": [{sym x$…}, {sym k$…}], "body": …}]}`
- `RunWith`: `{"body": <expr, not a lambda>, "handler": <expr, normally a Handler>}`
- An op used as a value (`let f = MyEff.inc`) is eta-expanded to `Lambda(arg0$… -> ApplyOp(MyEff.inc, arg0$…))`.
  The existing `unEtaExpand` only collapses `ApplyDef` / `ApplyLocalDef`, so this stays a `Lambda`
  whose body is an `OpCall`. That's correct, because there is no op-as-value expression.
- `Error` nodes (e.g. example13, which uses an undeclared `MyEff`) are already rejected as unsupported kinds.

## Step 1: extend the dumper (`../flix`, i.e. the CFAFlix repo; jar 0.79.0 == source `Version.scala`)
`main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala`:
- `toJson`: group the user `root.effects.values` (`eff.sym.loc.source.origin.isUser`) by source,
  the same way as defs. Iterate the **union** of def-sources and effect-sources, so a file with only
  effects still gets a JSON. Emit `"effects"` (sorted by loc like defs) next to `"defs"`.
- new `visitEffect(eff: Effect)`: `obj("name" -> eff.sym.toString, "loc" -> …, "ops" -> eff.ops.map(op =>
  obj("name" -> op.sym.toString, "loc" -> visitLoc(op.loc), "fparams" -> op.spec.fparams.toList.map(visitFormalParam),
  "retType" -> visitType(op.spec.retTpe), "eff" -> visitType(op.spec.eff))))`
  (`TypedAst.Effect(…, sym, tparams, ops: List[Op], loc)`, `Op(sym, spec: Spec, loc)`, `Spec.fparams: Nel[FormalParam]`).
- Update the scaladoc header.
- Build with `./mill flix.assembly` in `../flix`, then copy `out/flix/assembly.dest/out.jar` over
  `FlixCFA/flixWithDump.jar` (which is tracked in git, so the swap is revertible).
- Check that the existing examples dump identically apart from the new `"effects": []`.
- Commits in either repo only when asked.

## Step 2: `src/Deserialize.flix` → new surface AST
- `programFromJson`: `effects` is **optional** (missing ⇒ `[]`, so the old dumps and inline test JSON
  keep working) → `Ast.SurfaceFrag.EffDecl(name, ops)`. Then `defs` →
  `Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(…))`. Order: effects first, then defs.
- `effFromJson` / `opDeclFromJson`: `SurfaceOpDecl(op.name, paramSyms(fparams))`. This reuses `paramSyms`,
  which drops the synthetic `_unit$…` param of nullary ops, just as for defs.
- `exprFromJson`:
  - `"ApplyOp"` → `OpCall(target, args)` (replaces today's "unsupported: effect operation call" error)
  - `"Handler"` → `Handler(effect, rules ↦ SurfaceOpImpl(op, paramSyms(fparams), exprFromJson(body)))`,
    with `k` kept as the last param
  - `"RunWith"` → `Run(exprFromJson(body), exprFromJson(handler))`
- Tag qualification: `SurfaceFrag.SurfaceFunDecl` clashes with the `SurfaceFunDecl.SurfaceFunDecl` tag
  already imported, so always write the fragment tag qualified (`Ast.SurfaceFrag.SurfaceFunDecl`).
  The same applies to `EffDecl`, which exists in both `SurfaceFrag` and `Fragment`.
- Module doc: add the new kinds to the supported subset.

## Step 3: `src/Anf.flix` → new flat AST
- `program`: `registerTopLevel` and the def loop only look at `SurfaceFunDecl` fragments. Each
  `SurfaceFrag.EffDecl(n, ops)` becomes `Fragment.EffDecl(EffDecl(n, ops ↦ OpDecl(name, params)))`,
  **unchanged**: a declaration has no code, op names are global symbols matched by name between
  `OpCall` and `OpImpl` (like lambda labels, never renamed), and leaving them alone keeps the `%n`
  numbering unchanged. Fragment order is preserved.
- `anfExpr` new cases (the state/`restoreEnv` discipline is the same as for `Lambda`):
  - `OpCall(op, args)`: a compound like `Call`. `anfExprs(args)`, then a fresh `t`,
    `LetStm(Let(t, OpCall(op, args')))`, tail `Var(t)`.
  - `Handler(eff, impls)`: an **atomic value** like `Lambda`. Each `SurfaceOpImpl(op, ps, body)`
    becomes `OpImpl(op, ps', stmts, tail)` via `anfFun` (params including `k` are freshened, so `k(…)` in the
    body stays bound), with the env restored after each impl. No statements are emitted.
  - `Run(body, h)`: evaluation and numbering order:
    1. `(sh, th, st1) = anfExpr(st, h)`, where `th` is atomic (a `Handler` value, or a var)
    2. `(lbl, st2) = nextFresh(st1, "thunk")`, giving `thunk%n`, which is unique via the global counter
    3. `(sb, tb, st3) = anfExpr(st2, body)`; these statements stay **inside** the thunk body (not hoisted),
       and the env is restored afterwards
    4. a fresh `t`, emitting `sh ++ [LetStm(Let(t, Call(th, [Lambda(FunDecl(lbl, Nil, sb, tb))])))]`, tail `Var(t)`
- Validators: `isAtomic` gains `Handler`; `isSimple` / `exprAnfOk` gain `OpCall` (atomic args);
  `exprAnfOk` / `tailAnfOk` check `Handler` impl bodies the same way as `funDeclAnfOk`;
  `fragBinders` / `fragAnfOk` treat `EffDecl` as having no binders and as always OK.
  (Lambda and handler params are not collected as binders today; that stays consistent.)
- Module doc: describe effects, the run → thunk desugaring, and op names not being renamed.

## Step 4: `src/Analysis.flix` (compile fix only)
- `collectFactsFragment`: `case Ast.Fragment.EffDecl(_) => ???`
- `collectFactsExpr`: `case Expr.OpCall(_, _) => ???` and `case Expr.Handler(_, _) => ???`, placed before `case _`.
- Consequence: any program using effects (incl. `run`, which becomes `Call(Handler…)`)
  throws `HoleError` when you run `testing(n)` on it. Effect-free programs are unaffected.

## Step 5: tests
- Rewrap every surface program: `SurfaceProgram(Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(…)) :: …)` in
  `test/TestAnf.flix`, `test/TestDeserialize.flix` (incl. the `DumpFile` name extraction) and `test/TestAnalysis.flix`.
  The expected flat outputs are unchanged.
- New ANF tests (expected names follow the order above):
  - `testAnfRun`: `def h(f) = run { f(1) } with handler E { def op(x, k) = k(x) }` →
    `h%0(f%1): let t%7 = Handler("E", [OpImpl("E.op", [x%2, k%3], [let t%4 = k%3(x%2)], t%4)])(thunk%5 = λ(). let t%6 = f%1(1); t%6); t%7`
  - `testAnfOpCall`: `OpCall("E.op", [x + 1])` → the operand temp, then `let t = OpCall("E.op", [t'])`
  - `testAnfEffDeclPassthrough`: `EffDecl` is kept verbatim, and the def numbering is unaffected
- New deserializer tests, using inline JSON from the **rebuilt** dumper on an example14-style program
  (decl + handler + run + op call + op used as value), with the expected surface AST taken from that dump.
  Also one test with an old-style JSON that has no `"effects"` key (backward compatibility).
- `TestAnalysis`: unchanged apart from the rewrapping.

## Verification
1. In `../flix`: `./mill flix.assembly` succeeds; dump example3 with old and new jar, then diff: only `"effects": []` differs.
2. `java -jar flixWithDump.jar check`, then `test`: all old tests plus new ones pass, except the
   known `testDeserializeDumpFile` (missing `../dslsample`).
3. REPL `testing(3)` / `testing(9)`: the same solver output as before.
4. REPL `testing(14)`: deserialization and ANF succeed (print `Anf.program` output), then the analysis
   stops with `HoleError`. That's expected until effect facts are designed.
5. Write the implementation log to `.agents/EFFECTS-DESERIALIZE-ANF.md`.
