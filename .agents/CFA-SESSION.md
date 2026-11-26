# FlixCFA — session log and proposal (2026-11-25)

Goal (from README): flow-insensitive 0-CFA for a subset of Flix (no heap, no
effects, no traits), constraints generated from the DSL AST and solved by
Flix's own Datalog engine. Pipeline: `--Xdump-ast` JSON → `Deserialize` →
`Ast.Program` → `Anf.program` → Datalog facts → solver.

Branch: `cfa/flow-insensitive-0cfa` (renamed from `fix/fact-collection`).
Commits on top of `main` (@ dfe5b1c): `44a6b11`, `9c944ec`, `ca19002`.

## 1. State found at session start

`main` did not compile: `src/Analysis.flix:54` used unbound names `a`/`b`
in the `IfThenElse` case of `collectFactsExpr`.

Deeper problems in fact collection / rules (all diagnosed, then fixed):

1. `Call`, `Formal`, `Actual` facts were never emitted anywhere → the
   argument-flow and return-flow rules could never fire; the solver
   degenerated to let-alias propagation.
2. `Let(x, "${e}")` / `Ret("${ret}", f)` stringified whole AST nodes
   (`"Var(x%1)"`, `"Binary(...)"`), which can never join with plain names.
3. Rules 3–4 had `PosFun(f, e)` unconnected to `Call(c)` — the TIP rules
   assume procedural statements (`x = f(a)`) where the statement names the
   callee; in a let/ANF language the call site is the let binder, so a
   `Callee(c, g)` join is required.
4. The `IfThenElse` let-case did not recurse into branches (lambdas inside
   branches were lost).
5. `Main.testing()` ran the solver pre-ANF while `run_json` ran post-ANF.
6. ANF freshened top-level def names (`bar` → `bar%0`) without registering
   them in the env, so references (`Var("bar")`, from `ApplyDef` targets)
   never joined `FunDecl("bar%0")`.
7. Double ANF application in one `Main` variant produced double-suffixed
   names (`bar%0%0`).

## 2. What was fixed on the branch

- `44a6b11` — `Analysis.flix`: fixed the compile error; facts are now
  structural: `Call(c)` / `Callee(c, g)` / `Actual(c, e, i)` keyed on the
  let-bound call site `c`; `Let` facts only for `Var`/`Lambda` rhs; if-branch
  recursion; rules join callee↔call-site. `Anf.flix`: top-level def names are
  pre-registered in the env (`registerTopLevel`) so references are renamed
  consistently (keeps existing ANF tests green). `Main.flix`: solver runs
  post-ANF. Result: `flix run` on `examples/example3.flix` prints
  `PosFun(inc%1, f$30816%4)`, `PosFun(dec%2, f$30816%4)` — bar's parameter `f`
  receives `inc` and `dec`. `flix test`: 14/14.
- `9c944ec` / `ca19002` — settled the `PosFun` argument order. Convention
  (final): **`PosFun(x, y)` means `x ∈ [[y]]`** (y points to x). The `Let`
  rule is `PosFun(y, x) :- Let(x, e), PosFun(y, e)`; call-rule heads are
  `PosFun(o, a)` / `PosFun(o, c)`. The intermediate commit `9c944ec` had the
  opposite convention (`x ~~> y`); `ca19002` reverted to `x ∈ [[y]]`.
  Regression test `testPosFunLetAliasOrder` in `test/TestAnalysis.flix`:
  `let f = foo` must yield `PosFun(foo%0, f%2)`, not the reverse.
  `flix test`: 15/15.

Verified Datalog mechanics in a scratch project (`/tmp/cfaproto`, Flix 0.79
jar): empty `inject Nil into R/1` is fine; derived relations, multi-atom
rules fine.

## 3. The let-in-expression problem (motivates the proposal)

The surface AST (v3) has no `LetExpr` — `let` exists only as a `Statement`
in a `FunDecl` body. The compiler dump puts `Let` nodes in *expression*
positions too. Verified by dumping
`def foo(): Int32 = if (true) { let x = 4; x } else { 2 }`
(`/tmp/dslsample`): the dump is
`IfThenElse(Cst true, Let(x$…, 4, Var x$…), Cst 2)`.
Feeding it through `Deserialize` gives:

```
ERR: unsupported expression kind [kind=Let, loc={"end":[2,29],"start":[2,17]}]
```

because `exprFromJson` has no `"Let"` case (`Let` is only consumed by
`flattenBody`, used for def/lambda/`LocalDef` bodies and `Stm`/`Discard`).
So any `let` inside an `if` branch, call argument, or operand is rejected
before ANF. example3 only works because its if-branches are calls.

Related: TIP textbook rules are stated over procedural statements and don't
map directly onto a let-based language; the adaptation used here is to key
call sites on the ANF let binder.

## 4. Proposal: two-layer AST — IMPLEMENTED 2026-11-26, with deviations

> Implemented on this branch; see `.agents/TWO-LAYER-AST.md` (log) and
> `.agents/TWO-LAYER-AST-PLAN.md` (plan). Deviations from the text below: the
> surface layer is `Ast.SurfaceProgram`/`SurfaceFunDecl`/`SurfaceExpr` *next to* the
> unchanged flat layer (`Ast.Program`/`Statement`/…, no `Anf.AProgram`); local defs
> are a surface `LocalDef` case that ANF turns into `FunDeclStm` (not a let-bound
> lambda), so `Statement` and Analysis's `FunDeclStm` case stay.

Problem: the flat statement list is needed *after* normalization (one node
per let → trivial fact generation and a future CFG), but must not restrict
the *surface* AST (which needs `let` in expression positions).

Proposal:

- `Ast` = surface syntax: `FunDecl(String, List[String], Expr)` (body is one
  `Expr`); `Expr` gains `case LetExpr (Let, Expr)`; delete `Statement`,
  `LetStm`, `FunDeclStm`.
- `Deserialize` becomes structure-preserving: `"Let"` → `LetExpr`;
  `LocalDef` → `LetExpr(name, Lambda(FunDecl(name, …)))`; `Stm`/`Discard` →
  nested `LetExpr`; delete `flattenBody`/`stmLets`. Let-in-if then
  deserializes.
- `Anf` owns the flat form as its output type: `AProgram(List[AFunDecl])`,
  `AFunDecl(String, List[String], List[Let], Expr)` (flat lets + atomic
  tail, reusing `Ast.Let`/`Ast.Expr`). `anfExpr` gains a `LetExpr` case:
  normalize rhs, emit the let, recurse on the body — this hoists branch-lets
  out of `if`s, making branches atomic (standard ANF; sound while there are
  no effects).
- `Analysis.solver: Anf.AProgram -> …`; fact collector over `List[Let]`;
  no `FunDeclStm` case (local defs arrive as let-bound lambdas). Rules
  unchanged.
- `Main`: deserialize → `Anf.program` → `solver`.
- Tests: update `TestAnf`/`TestDeserialize` to new shapes; add
  let-inside-if end-to-end (dump in `/tmp/dslsample`) and local-def-as-let;
  keep `TestAnalysis`.

Alternatives rejected: (a) status quo — deserializer hard-errors on valid
programs, ANF is nearly identity; (b) single AST with flattening fused into
the fact collector — fewer types but loses the explicit normalized term a
future CFG wants (README step 3).

Verification plan: `flix run` on example3 unchanged (`inc/dec ∈ [[f]]`),
`flix test` all green incl. new cases, let-in-if dump deserializes OK.

## 5. Scratchpad artifacts (not in repo)

- `/tmp/cfaproto` — Datalog prototype: verified fact scheme + rules, empty
  inject, alias-order experiment (current rules gave `PosFun(foo, _f)`,
  consistent convention gives `PosFun(_f, foo)`).
- `/tmp/cfaproto2` — copy of `src/` used to print `Anf.program` output for
  `def foo(): Unit = let x = 4; x + 1` (tail is lifted: `let t%2 = x%1 + 1;
  t%2`) and to run the deserializer on the let-in-if dump.
- `/tmp/dslsample` — mini Flix project whose `--Xdump-ast` output contains
  a `Let` in an if-branch.

## 6. Next steps

1. ~~Implement the two-layer AST proposal on this branch.~~ Done (see §4).
2. Add the solver tests proposed earlier (constants/Unit, if-with-function-
   branches, lambda binding, local defs, recursion, shadowing, positional
   args, function-returning-function, alias chains, end-to-end example3),
   plus a `CallGraph(c, l) :- Call(c), Callee(c, g), PosFun(l, g)` query.
3. Later: k-CFA (add context columns to `PosFun`), effects/heap (extra
   relations; flow-insensitive so no store).
