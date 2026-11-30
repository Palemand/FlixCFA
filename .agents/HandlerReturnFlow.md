# Handler return flow

`src/Analysis.flix:49` has one rule that reads like a special case for
"a handler used as a function". It is not a special flow shape: it is the ordinary
return rule, with one extra entry in `Ret` that the fact collector cannot write down.

```
PosFun(o, c) :- Call(c), Callee(c, g), PosFun(h, g), OpImpl(h, op, k), Actual(c, lam, 0), Ret(r, lam), PosFun(o, r).
```

## A run is an ordinary call site

`run { e } with h` is sugar for thunking: `Anf` turns it into

```
let t = h'(thunk%n)      // h' = the handler value, thunk%n = () -> e
```

so a run site is a call whose callee is a handler value and whose only actual is the
thunk. `collectFactsStm` records it like any other call, and `collectFactsExpr` /
`collectFactsOpImpl` add the handler's own facts:

| fact | meaning for `let t%9 = handler%2(thunk%8)` |
| --- | --- |
| `Call("t%9")` | the run's binder is the call site |
| `Callee("t%9", "handler%2")` | the handler, inline; `Callee("t%9", "h%6")` when it comes from a `let` |
| `Actual("t%9", "thunk%8", 0)` | the thunk |
| `FunDecl("thunk%8")`, `Ret(<tail of e>, "thunk%8")` | the thunk's own returns, from `collectFactsFDecl` |
| `FunDecl("handler%2")` | a handler label is its own value (`PosFun(x,x) :- FunDecl(x)`) |
| `OpImpl("handler%2", "MyEff.inc", "k%5")` | the rules the handler installs |
| `Ret(<rule tail>, "handler%2")` | abortive rule: the run's value is the rule's value |

The callee type says the same thing as the desugaring: `h : (Unit -> a \ ef) -> a \ ef - Eff1`.
`t%9` is fed by return flow, like any call result — there is nothing special about
the binding.

## The two normal rules

```
//argument flow: the i-th actual at c flows into the i-th formal of every lambda g points to
PosFun(o, a) :- Call(c), Callee(c, g), PosFun(f, g), Formal(a, f, i), Actual(c, e, i), PosFun(o, e).
//return flow: the return value of every lambda g points to flows back to call site c
PosFun(o, c) :- Call(c), Callee(c, g), PosFun(f, g), Ret(r, f), PosFun(o, r).
```

For a run site, argument flow has nothing to do: the handler declares no parameters
(it does not bind the thunk, it applies it), so no `Formal(·, handler%2, i)` exists —
`testPosFunHandlerBoundByLet` shows the callee need not even be syntactically a
handler value, only a points-to target.

## What the handler's `Ret` already covers

`collectFactsOpImpl` emits `Ret(<rule tail>, handlerLabel)` for every rule: if a rule
does not resume, the value of the `run` *is* the value of that rule. So the abortive
half of handler return flow already goes through the ordinary return rule, with
`f = handler%2` — that is all `testPosFunOpInvocationAbortive` observes.

## The one entry that is missing

If the handled body completes without performing an operation, the run's value is the
thunk's value. In `Ret` terms:

```
Ret(·, h) = { rule tails }  ∪  { returns of the thunk h is applied to }
```

A union, not an equality: the two halves are "aborts" and "completes". The first half
is static and already a fact. The second half is *not* a property of the label `h` —
which thunk `h` receives is decided by the run site (`Actual(c, ·, 0)`) together with
the handler's points-to set, since the callee may be a variable. A fact collector
cannot pair a handler label with a thunk label, so the sentence "a handler's return
expression is its thunk's tail" can only be stated in a rule.

That is precisely what line 49 says: `PosFun(h, g)` supplies the handler, `Actual(c, lam, 0)`
the thunk, and `Ret(r, lam)` the returns of that thunk. The callee in the rule is the
*thunk*, not the handler — the rule is the ordinary return rule applied to `Ret(·, thunk)`
in place of the missing `Ret(·, h)`.

Why it cannot be pushed into the facts: matching the syntactic shape
`Call(Handler(h, …), [Lambda(fd)])` in `collectFactsStm` and emitting
`Ret(<thunk tail>, h)` does make the plain return rule sufficient for an inline
handler — but `Callee(c, "h%6")` for a handler bound by a `let` has no such shape, and
`testPosFunHandlerBoundByLet` then stops passing. The rule is the general form, and
covers both.

## Minor remarks on the current text

* `Call(c)` is redundant next to `Callee(c, g)` (the collector emits both together).
* `op` and `k` are only used as don't-cares: `OpImpl(h, _, _)`.
* (Fixed.) The thunk used to be matched by the raw actual string (`Ret(r, lam)` with `lam`
  bound by `Actual(c, lam, 0)`), so a thunk that arrived through a variable (`h(biglamda)`,
  examples 23–26) was missed. This was masked by the per-do-site `Ret(<tail>, cont)` facts, which
  have since been removed. The rule now resolves the thunk through points-to:
  `Actual(c, e, 0), PosFun(lam, e), Ret(r, lam)`.
* `PosFun(lam, c)` would be wrong as a shorter formulation: the lambda label is the
  closure, not its results, so the closure label would end up in the run's points-to
  set. Going through `Ret` is what keeps the returned values only.
