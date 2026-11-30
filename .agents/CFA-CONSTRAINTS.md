# The 0-CFA as constraints (SPA style)

This document gives the Datalog rules of `solver` (`src/Analysis.flix`) as constraints, in the
style of *Static Program Analysis* (Møller & Schwartzbach), Chapter 10.3 "TIP with First-Class
Functions": one constraint variable per program point, tokens for function values, and
conditional constraints for each syntactic construct.

## Setting

The language is the flat ANF AST. Every right-hand side is either atomic or a single operation
whose sub-expressions are atomic, and every binder `X` is unique, so a `let` binder also names
its site.

**Tokens:**
- **Function tokens** `f`: top-level defs, lambdas, local defs and run thunks.
- **Handler tokens** `h`: one per `handler E { … }` expression.
- **Continuation tokens** `κ_c`: one per do-site `c` (its `cont$<line>$<col>` label).

For a function `f`, write `a¹_f … aⁿ_f` for its parameters and `E′_f` for its return
expression. A handler `h` has one rule `r_{h,op}` for each operation `op ∈ ops(h)`, with
parameters `a¹_r … aⁿ_r, k_r` (the resumption parameter `k_r` is last) and return expression
`E′_r`. For a site `X`, `fun(X)` is the function, lambda, thunk or rule whose body contains it
(the `InFun` fact).

**Constraint variables:**
- `⟦v⟧`, for every variable and atomic expression `v`: the tokens `v` may evaluate to
  (`PosFun(t, v)` ⇔ `t ∈ ⟦v⟧`).
- `H_op(f) ⊆ Handlers`, for every function `f` (rules included) and operation `op`: the handlers
  that may catch an `op` performed directly in `f` (`Handles(f, op, h)` ⇔ `h ∈ H_op(f)`).

## Constraints

**Values.** For each function `f`, handler `h` and do-site continuation `κ_c`:

```
f ∈ ⟦f⟧          h ∈ ⟦h⟧          κ_c ∈ ⟦κ_c⟧
```

**Let bindings.** For `X = E` with `E` atomic: `⟦E⟧ ⊆ ⟦X⟧`.
For `X = if E₀ then E₁ else E₂`: `⟦E₁⟧ ⊆ ⟦X⟧ ∧ ⟦E₂⟧ ⊆ ⟦X⟧`.

**Calls.** For `X = E(E₁,…,Eₙ)` and every function `f`:

```
f ∈ ⟦E⟧ ⟹ ⟦E₁⟧ ⊆ ⟦a¹_f⟧ ∧ ⋯ ∧ ⟦Eₙ⟧ ⊆ ⟦aⁿ_f⟧ ∧ ⟦E′_f⟧ ⊆ ⟦X⟧
```

A continuation `κ_c` of the do-site `Y = op(…)` behaves like a function whose only parameter is
`Y` and that has **no** return expression. Resuming feeds the do-site binder, and the value of
the resumption comes from the run (see "Resume value" below):

```
κ_c ∈ ⟦E⟧ ⟹ ⟦E₁⟧ ⊆ ⟦Y⟧
```

**Runs**, i.e. applying a handler (`run { e } with h` is `X = h(th)` after ANF). For
`X = E(E₁)`, every handler `h` and every function `th`:

```
h ∈ ⟦E⟧ ⟹ ⟦E′_{r_{h,op}}⟧ ⊆ ⟦X⟧                     for every op ∈ ops(h)   (a rule aborts)
h ∈ ⟦E⟧ ∧ th ∈ ⟦E₁⟧ ⟹ ⟦E′_th⟧ ⊆ ⟦X⟧                                         (the body completes)
```

**Possible handlers.** Let `X = E(E₁)` be a run site with `g = fun(X)`. For every handler `h`
and function `th`:

```
h ∈ ⟦E⟧ ∧ th ∈ ⟦E₁⟧ ⟹ {h} ⊆ H_op(th)                      for every op ∈ ops(h)
h ∈ ⟦E⟧ ∧ th ∈ ⟦E₁⟧ ⟹ H_op(g) ⊆ H_op(th)                   for every op ∉ ops(h)   (op passes through h)
h ∈ ⟦E⟧ ⟹ H_op(g) ⊆ H_op(r_{h,op′})                       for every op, every op′ ∈ ops(h)   (a rule runs outside h)
```

For every call site `X = E(…)` with `g = fun(X)` and every function `f`:

```
f ∈ ⟦E⟧ ⟹ H_op(g) ⊆ H_op(f)                                for every op   (a callee inherits its caller's handlers)
```

**Do-sites.** For `X = op(E₁,…,Eₙ)` with continuation `κ`, `g = fun(X)`, and every handler `h`
with `op ∈ ops(h)`, where `r = r_{h,op}`:

```
h ∈ H_op(g) ⟹ ⟦E₁⟧ ⊆ ⟦a¹_r⟧ ∧ ⋯ ∧ ⟦Eₙ⟧ ⊆ ⟦aⁿ_r⟧ ∧ {κ} ⊆ ⟦k_r⟧
```

Nothing flows back into `⟦X⟧` here: an invocation is not a call.

**Resume value.** Let `Y = E(E₁)` be a call site, `κ` the continuation of a do-site `op(…)`
with `g = fun` of that do-site, `h` a handler, and `Z = E″(E₁″)` a run site:

```
κ ∈ ⟦E⟧ ∧ h ∈ H_op(g) ∧ h ∈ ⟦E″⟧ ⟹ ⟦Z⟧ ⊆ ⟦Y⟧
```

Resuming runs the rest of the whole handled computation, which is then handled again by the
deep handler. Its value is therefore the value of a run of a handler that may have captured `κ`.

**Bookkeeping**, not used by the other constraints: `op ∈ ⟦op⟧` and `r_{h,op} ∈ ⟦op⟧`.

### Relation to the cubic algorithm

The SPA form is `t ∈ x ⟹ y ⊆ z`. Most constraints above fit it directly, including the
`H_op` ones, where the tokens are handlers. The run and resume constraints have two or three
premises. They are still monotone, so a unique least solution exists. The cubic algorithm
handles them as nested conditionals, for example `h ∈ ⟦E⟧ ⟹ (th ∈ ⟦E₁⟧ ⟹ ⟦E′_th⟧ ⊆ ⟦X⟧)`:
when the outer condition becomes true, the inner conditional constraint is registered. The
cubic bound no longer holds, because the resume constraint ranges over triples (`κ`, `h`, `Z`).

## Datalog rules → constraints

| Datalog rule in `solver` | Constraint |
| --- | --- |
| `PosFun(x, x) :- FunDecl(x)` | `f ∈ ⟦f⟧`, `h ∈ ⟦h⟧`, `κ ∈ ⟦κ⟧` |
| `PosFun(y, x) :- Let(x, e), PosFun(y, e)` | let bindings |
| argument flow / return flow | calls (incl. a handler's rule tails as its `Ret`) |
| handler-return rule (`Actual(c, e, 0), PosFun(lam, e), Ret(r, lam)`) | run: the body completes |
| `RunOf(r, h)` | the premise `h ∈ ⟦E⟧` at a run site |
| the four `Handles` rules | possible handlers |
| op argument flow, `PosFun(ct, k) :- OpInvoke…` | do-sites |
| resume rule (`… RunOf(r, h), PosFun(o, r)`) | resume value |
| `PosFun(x, x) :- OpDecl(x)`, `PosFun(r, op) :- RuleOp(r, op)` | bookkeeping |

## Example: `examples/example27.flix`

In ANF with readable names:

```
give() { return 1 }
get()  { t1 = E.ask() [κ];  return t1 }
th()   { t2 = get();  return give }                  // the run's thunk
foo()  { y = h(th);  return y }
h = handler E { ask(k) { r = k();  return r } }      // one rule, r_ask
```

**Constraints.** The calls generate one conditional for every token. Only the ones whose
conditions can hold are listed:

```
give ∈ ⟦give⟧   get ∈ ⟦get⟧   th ∈ ⟦th⟧   foo ∈ ⟦foo⟧   h ∈ ⟦h⟧   κ ∈ ⟦κ⟧

get ∈ ⟦get⟧ ⟹ ⟦t1⟧ ⊆ ⟦t2⟧                                   (call t2 = get())
h ∈ ⟦h⟧ ⟹ ⟦r⟧ ⊆ ⟦y⟧                                         (run: rule aborts)
h ∈ ⟦h⟧ ∧ th ∈ ⟦th⟧ ⟹ ⟦give⟧ ⊆ ⟦y⟧                          (run: thunk completes)

h ∈ ⟦h⟧ ∧ th ∈ ⟦th⟧ ⟹ {h} ⊆ H_ask(th)                        (thunk runs under h)
h ∈ ⟦h⟧ ⟹ H_ask(foo) ⊆ H_ask(r_ask)                          (rule runs in foo's context)
get ∈ ⟦get⟧ ⟹ H_ask(th) ⊆ H_ask(get)                         (get inherits th's handlers)

h ∈ H_ask(get) ⟹ {κ} ⊆ ⟦k⟧                                   (do-site t1 = E.ask())
κ ∈ ⟦k⟧ ⟹ ⟦()⟧ ⊆ ⟦t1⟧                                         (resume r = k() feeds t1)
κ ∈ ⟦k⟧ ∧ h ∈ H_ask(get) ∧ h ∈ ⟦h⟧ ⟹ ⟦y⟧ ⊆ ⟦r⟧               (resume value = run value)
```

**Least solution** (non-empty values, without the self tokens):

```
H_ask(th)  = {h}
H_ask(get) = {h}
⟦k⟧ = {κ}
⟦y⟧ = {give}
⟦r⟧ = {give}
```

`H_ask(foo) = H_ask(r_ask) = ∅`, because nothing handles `ask` outside the run.

The last constraint gives `give ∈ ⟦r⟧`. That pair was missing before the resume fix. The old
per-do-site `⟦t1⟧ ⊆ ⟦r⟧`, which was `Ret(tail, cont)`, would have put `get`'s return value there
instead.
