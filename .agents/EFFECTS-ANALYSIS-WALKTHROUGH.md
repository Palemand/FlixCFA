# Effects in the analysis — what changed and why

Branch `vibeplayground` (`4f6d31b` + `1d20c45`); this file is a walkthrough, not a spec.
Prior discussion: `CONTINUATIONS.md` (model), `CONTINUATION-IN-AST.md` (AST shape + plan).

## The idea in one paragraph

An **operation invocation is not a call**: `let x = E.op(a)` hands its arguments to the handler
rule and *nothing is returned to `x`*. `x` is fed by **resumption** — the resumed value is whatever
the rule passes to its continuation `k`. The rule's own value is the value of the **`run`** that
installed the handler (which also covers the abortive case). So four edges, one of them inverted:

```
invocation args ──► rule parameters
rule value      ──► run result            (abortive: the rule IS the result)
run result      ──► value of k(v)         (resuming yields the rest of the computation)
k's argument    ──► do-site binder        (resumption lands where the invocation was)
```

plus dispatch: every rule is a value of the operation it implements.

## Facts

| fact | meaning | emitted for |
|---|---|---|
| `FunDecl(l)` | `l` is a callable label | defs, lambdas, handler values, continuations, rules |
| `Let(x, e)` | `[[x]] ⊇ [[e]]` | `let x = y` / `let x = lam` |
| `Call(c)`, `Callee(c, g)`, `Actual(c, e, i)` | call site `c` calls the value of `g` with `e` at `i` | real calls only |
| `Formal(a, f, i)`, `Ret(r, f)` | `a`/`r` is the i-th param / the return of callable `f` | defs, lambdas, rules, continuations, handlers |
| `OpDecl(op)` | the operation declared | `eff` declarations |
| `OpImpl(h, op, k)` | handler `h` implements `op`, resumption param `k` | handler rules |
| `RuleOp(r, op)` | `r` is the label of a rule implementing `op` | handler rules |
| `OpInvoke(c, op, ct)` | `c` is a do-site of `op` with continuation `ct` | `let c = E.op(…)` — **not** a `Call` |

A rule's label is `handler%n` + the qualified operation name (`handler%3.MyEff.inv`), minted in the
collector; the `rule%n` field that `Anf` also mints stays unused.

## Rules

Existing rules are untouched. Three new/changed ones:

```
// dispatch
PosFun(r, op) :- RuleOp(r, op).

// invocation argument flow (no return half -- deliberately)
PosFun(o, a) :- OpInvoke(c, op, ct), RuleOp(r, op), Formal(a, r, i), Actual(c, e, i), PosFun(o, e).

// continuation pooling (context-insensitive, per operation)
PosFun(ct, k) :- OpInvoke(c, op, ct), OpImpl(h, op, k).
```

Everything else is the old machinery applied to new names: `k(v)` inside a rule body is an ordinary
call whose callee value is a continuation, so the stock argument and return rules give

```
Actual(k-site, v, 0) + Formal(do-site-binder, cont, 0) ──► v ∈ [[do-site binder]]
Ret(enclosing tail, cont)                              ──► run value ∈ [[k(v)]]
```

## What changed, file by file

- **`src/Ast.flix`** — `exprToString` prints a `Handler`'s label. Without it the run desugaring
  `let res = handler(thunk)` has `Callee(res, <printed value>)`, so the handler is unreachable and the
  run's result never fills.
- **`src/Analysis.flix`**
  - do-site: `OpInvoke(x, op, cont)` + `FunDecl(cont)` + `Formal(x, cont, 0)` +
    `Ret(enclosing tail, cont)` + `Actual`s, and **no** `Call`/`Callee`. Keeping the do-site out of
    the call relation is what stops the general return rule from inventing an invocation return.
  - rule: `RuleOp`, `FunDecl(rule)`, `Formal(pᵢ, rule, i)`, and `Ret(ruleTail, handler)` — the
    abortive case, aimed at the run rather than at the do-site.
  - handler: `FunDecl(handler)`; `handlerReturns` records `Ret(thunkTail, handler)` for the normal
    case, so the run's result is `thunk tail ∪ rule tails`.
- **`test/TestAnalysis.flix`** — `testPosFunOpInvocationResume` / `…Abortive`, built from a
  *function-valued* operation argument (see below). 31 tests pass.
- **`examples/example22.flix`** — minimal program in which the value flow is observable.

## Why the tests use a function-valued argument

Constants and primops are not value sources in this analysis: `let t = Int(1)` and
`let t = x + 1` emit no `Let` fact, so `[[t]] = ∅`. Any Int-threaded example (`example20`,
`example21`) therefore shows only pooling and dispatch — correctly, but vacuously. Passing a
*function* (`run { MyEff.inv(give) }`) makes the whole chain observable:

```
(give%0, f%5)                     argument → rule parameter
(cont$2$15, k%6)                  continuation ∈ [[k]]
(handler%3.MyEff.inv, MyEff.inv)  dispatch
(give%0, t%9)                     resumption → do-site binder
(give%0, t%10)                    run result
```

and with `def inv(f, k) = give` (never resumes) `(give%0, t%9)` disappears while `(give%0, t%10)`
stays — the invocation returns nothing, the run does.

## Known limits

1. **No constants/primitives in the value domain** — Int flow is invisible.
2. **Pooling is per operation, not per run site**: two handlers of `MyEff.inc` each receive both
   do-sites' continuations (4 crossed edges). A syntactic `Encloses(handler, cont)` filter would cut
   this for do-sites written inside their own `run`; do-sites in a plain function that is called
   from a run (`example21`) need reachability or contexts.
3. **`handlerReturns` only fires when the callee is a literal `Handler`** (true for ANF desugaring;
   a let-bound handler passed around is missed).
4. **A do-site inside a rule body** inherits the *outer* body's tail as its continuation return.
5. `rule%n` is minted but unused; the rule label is `handler%n.op` (concatenation in the collector).
