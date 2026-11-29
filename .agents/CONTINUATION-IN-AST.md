# Continuations in the AST — design, and plan for Deserialize + ANF

Branch `Effects`, after `974fa4a` ("Added ex 18 and continuation to the AST").
Discussion + plan only, no implementation.

Current state (measured, not remembered): `java -jar flixWithDump.jar check` reports
**27 errors** across `src/Deserialize.flix` (3), `src/Anf.flix` (11), `src/Analysis.flix` (3),
`test/TestAnf.flix` (6), `test/TestDeserialize.flix` (3). The project does not compile since the
`Cont` field landed; the last known good baseline is 27 pass / 1 known fail
(`testDeserializeDumpFile`, missing `../dslsample`).

**Decisions so far**
1. (2026-11-29, user) The continuation label lives on `OpCall` — the do-site — not on the handler
   rule. A call-rule-shaped constraint (`cont ∈ [[k]]`) then produces the resume edges, at the cost
   of context insensitivity.
2. (2026-11-29, user question) `Cont` carries **only the label**; the "run's value flows out of the
   `k` application" link is derived in `Analysis` from the call that receives the do-site's thunk,
   not baked into the node as enclosing context.

## 1. What `974fa4a` did, and why it is the wrong carrier

```flix
pub enum SurfaceCont(String, String)                                  // (label, param)
pub enum SurfaceOpImpl(String, SurfaceCont, List[String], SurfaceExpr)
pub enum Cont(String, String)                                         // (label, param), same shape
pub enum OpImpl(String, Cont, List[String], List[Statement], Expr)
```

The continuation became a field on the *rule*, with (presumably) `k` leaving `params`.

- **It contradicts the finding it is modelled on.** `CONTINUATIONS.md` §2/§4: continuations are
  runtime data, never AST structure; `k` is the rule's **last formal**, typed as an ordinary arrow —
  in the dump, `"Int32 -> Int32 \\ ef & (~E)"`, indistinguishable from any other arrow value.
- **A rule cannot name its resumption point.** A continuation is defined by where it resumes
  (`CONTINUATIONS.md` §6: `cont@foo`, formal = do-site binder, result = run's value). Under context
  insensitivity any do-site may resume into any rule, so a rule-side stub has no fillable body, and
  `Cont.param` is a second copy of `params.last`.
- **`Deserialize` has nothing honest to put in it.** The dump has no continuation node; the only
  option is minting `cont$<line>$<col>` from `k`'s loc, which is a naming decision, i.e. ANF's job.
- **Plumbing without a consumer.** 27 errors in 5 files, and `Fact.OpCall` from the same commit is
  emitted but never injected into the datalog program.

What survives from it: the continuation must be a *named value*, and `k` is a formal that the
continuation flows into. Both are kept below; only the carrier moves.

## 2. Target shape

The do-site owns the continuation, so the label rides on the node instead of on a sibling statement
and cannot desync from the binder it resumes.

```flix
// both layers: the continuation is a value with a loc-derived label, minted in Deserialize
pub enum Cont (String)                      // `cont$<line>$<col>` of this do-site

// flat layer
pub enum OpImpl (String, String, List[String], List[Statement], Expr)
                                            // rule label `rule%n`, op, params (k LAST), …
pub enum Expr { … OpCall (String, Cont, List[Expr]) … }

// surface layer: same Cont, no Loc field anywhere
pub enum SurfaceExpr { … OpCall (String, Cont, List[SurfaceExpr]) … }
pub enum SurfaceOpImpl (String, List[String], SurfaceExpr)          // op, params (k last), body
```

Delete `SurfaceCont` and the rule-side `Cont`; keep `k` in `params` (freshened like any formal); give
`OpImpl` a fresh `rule%n` label. `Cont` stays a one-field wrapper rather than a bare `String` because
the op name next to it is also a string — the tag documents the field and makes argument order
mistakes a type error.

`Cont` deliberately holds **no result variable**. A do-site's enclosing run is lexical context; once
`run` is desugared into `let res = handler(thunk)` there is no `Run` node left to read it from, and
threading it through `anfExpr`/`anfFun`/`anfExprs` (~20 call sites) would put enclosing context into a
local node — with an `Option` that is `None` exactly in the uninteresting case
(`def f(): T \ E = E.op(1)`, a do-site nobody runs). The edge is recovered in `Analysis` instead:
any do-site inside a nullary lambda passed as a call argument has that call's result as its
continuation's result — exactly right when the callee is a handler, a harmless over-approximation
otherwise. That recognition is needed anyway to attach the handler's thunk argument (§5.2).

Facts from the two minted names, three of them out of one node:

| fact | source | what it buys |
|---|---|---|
| `FunDecl(cont)`, `Formal(t, cont, 0)` | `let t = OpCall(op, Cont(cont), args)` | the resumed argument flows into the do-site binder `t` through the **existing** call rule |
| `Ret(res, cont)` | `Analysis` walk: the nullary-lambda argument of `let res = f(…)` | the k-application's value flows out as the run's result — the handler-loop fixpoint of §6 |
| `PosFun(cont, k)` | `ContParam(k, rule)` over all rules | the pooling edge: every do-site's continuation is a possible `k` in every rule |

Why `k` stays a param and the rule gets a label instead: the rule must be a *label* for
`PosFun(rule, op)` (dispatch) and `Ret(rule's tail, rule)` (a rule's value is the do-site's value,
which also covers the abortive case), and `PosFun(cont, k)` needs `k` to be a real formal that `k(v)`
resolves against. Both need the rule to be a callable like any function; neither needs a new
parameter kind.

## 3. One new rule, not a new rule *set*

The "version of the function call rule" collapses into the existing rule if the do-site is collected
as an ordinary call site: `Call(t)`, `Callee(t, op)`, `Actual(t, aᵢ, i)`. Then

```
PosFun(o, a) :- Call(c), Callee(c, g), PosFun(f, g), Formal(a, f, i), Actual(c, e, i), PosFun(o, e).
PosFun(o, c) :- Call(c), Callee(c, g), PosFun(f, g), Ret(r, f), PosFun(o, r).
```

apply unchanged to `k(v)` inside a rule body (`Callee(c, "k%5")`, `PosFun(cont%n, k%5)` → the `cont`
stub supplies `Formal(t, cont, 0)` / `Ret(res, cont)`). The only genuinely new rule is the
context-insensitive pooling

```
PosFun(c, k) :- ContParam(k), ContSite(c).
```

plus one dispatch fact `PosFun(rule, op) :- RuleOp(rule, op).` (the old interpolated
`PosFun("${h}.${x}", y)` is replaced by a join on the op field — no name concatenation).
`Fact.OpCall` from `974fa4a` is redundant once the do-site is a call site, but it is left alone: analysis
work is out of scope for this change.

The four crossed resume edges of `CONTINUATIONS.md` §6 are the accepted cost of no context.

## 4. Plan: `src/Deserialize.flix` and `src/Anf.flix`

**Status: implemented (2026-11-29).** `check` clean, `java -jar flixWithDump.jar test` 29/29 pass
(the previously known `testDeserializeDumpFile` failure is gone too). Real dump of
`examples/example18.flix`, printed after ANF:

```
foo%0 = let t%11 = Handler(handler%3, MyEff,
                  OpImpl(rule%4, MyEff.inc, [x$15908%5, k$15910%6], …, …))
                (lam$8$8(_$15912%9 -> let t%10 = OpCall(MyEff.inc, Cont(cont$8$13), 2); t%10))
bar%1 = let x$15934%12 = Var(MyEff.inc); 8          // eta-expansion, so no continuation
h2%2  = … Handler(handler%14, … OpImpl(rule%15, MyEff.inc, […, k%17], …))(thunk%19 = () -> …)
```

As built, in addition to §2: the surface `OpCall` carries the `Cont` too — the label is minted in
`Deserialize` (loc-derived, like `lam$`), so there is no `Loc` field anywhere — and `rule%n` is a
counter name like `handler%n`. `Fact.OpCall` in `Analysis` is left exactly as it was (only arities
were fixed).

Compiler dump and jar stay untouched — no Scala change, no `flixWithDump.jar` rebuild.

### Step 1 — `src/Deserialize.flix` (done)

1. `opImplFromJson`: `Ok(SurfaceOpImpl(op, params, body))`; `k` stays the last `paramSyms` entry and
   `k`'s `type` field is not inspected (position is the whole signal in the compiler too).
2. `locStart(j): Result[String, (Int32, Int32)]`, shared by `lamIdFromLoc` and the new
   `contIdFromLoc`, which mints `Cont("cont$<line>$<col>")` for an `ApplyOp` node. Positions are only
   known here, so both labels are minted here.
3. Module doc: a "Continuations" paragraph — the continuation is the rule's last parameter (the
   deserializer does not special-case it), and every do-site gets a `cont$<line>$<col>` label, the
   same convention as the lambda labels.
4. No new JSON keys, no `unEtaExpand` interaction: `let x = MyEff.inc` still collapses to a `Var`,
   so the compiler's synthetic `ApplyOp` yields no continuation (verified on ex18).

### Step 2 — `src/Anf.flix` (done)

1. **Rules become labelled callables.** `anfOpImpls` mints `rule%n` before the params:
   `nextFresh(st, "rule")` → `anfFun` → `OpImpl(lbl, op, params1, stmts1, tail1)`; env restored per
   rule as today; `k` freshened like any other param (no special case).
2. **`OpCall` carries its continuation label.** Args first, then the temp `t%v`, then
   `LetStm(Let(t%v, OpCall(op, cont, ta)))` with the surface `Cont` passed through unchanged — it is
   loc-derived and unique, so no counter slot and no freshening (the treatment `lam$` already gets).
   No extra statement, so branch hoisting is unaffected. `anfExpr`'s signature and every recursion
   site are untouched.
3. **Validators.** `isSimple` / `exprAnfOk` check only the args (`Cont` holds no expression);
   `opImplAnfOk` has the 5-field `OpImpl`. Nothing added to `stmtBinders` / `fragBinders`: the cont
   label is loc-derived like `lam$` and is not a binder.
4. **Module doc.** Effects section rewritten: rule labels, the `Cont` payload, `cont` is a *name for a
   value*, not a body.

### Step 3 — compile gate (`src/Analysis.flix`, `test/`) (done, arity only)

- `collectFactsOpImpl` takes the 5-field `OpImpl`; `collectFactsExpr`'s `OpCall` pattern gains the
  `Cont` field. No rules and no new facts: `Fact.OpCall` is untouched and effect programs still yield
  the same (empty) graph as `CONTINUATIONS.md` §7 describes.

Tests: `testAnfOpCall` pins `Cont("cont$3$13")`; `testAnfRun` renumbered
(`handler%2, rule%3, x%4, k%5, t%6, thunk%7, t%8, t%9`); new `testAnfOpCallInRun` covers a handled
do-site inside a thunk; the two deserialize tests pin the `OpCall` positions from their dumps.

## 5. Out of scope, but needed before the graph shows anything (in this order)

1. `Ast.exprToString`: `case Handler(h, _, _) => h`. Today a handler call's `Callee` is the *printed*
   value, so the run's result gets no incoming flow (§7 "effects are dead").
2. Handler as a callable: `FunDecl(handler%n)` plus a formal for its thunk argument (the one param the
   compiler's lowering gives it) — otherwise the thunk value is dropped at the `Callee`.
3. Do-site as a call site + rule dispatch: `Call(t)`, `Callee(t, op)`, `Actual(t, aᵢ, i)`, and
   `RuleOp(rule, op)` → `PosFun(rule, op)`.
4. Continuation facts: `Formal(t, cont, 0)`, `ContParam(k, rule)` (last param), `ContSite(cont)`,
   `PosFun(cont, k)`, and `Ret(res, cont)` from the nullary-lambda-argument walk of §2.
5. Then §6's cycle closes: do binder → thunk → run result → cont → k site. Option 2 (next-do-site
   edges) is a later, cheap upgrade — statement order is available at the do-site.

## 6. Open decisions

| # | Decision | Recommendation |
|---|---|---|
| 1 | ~~Give `OpCall`'s continuation label to the surface layer too, or mint it in ANF only?~~ | Resolved: the surface carries it; `Deserialize` mints `cont$<line>$<col>` like `lam$`, and `Anf` passes it through. |
| 2 | Add the §5 facts in the same change, or keep Step 3 a pure arity fix? | Same change if the goal is a visible graph; otherwise Step 3 leaves effect programs empty but compiling. |
