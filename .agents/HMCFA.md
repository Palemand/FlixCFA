# HMCFA: handler m-CFA (`src/Hmcfa.flix`)

This is an implementation of Whiting & Germane, *HMCFA: A Precise and Practical Big-Step Control Flow
Analysis for Effect Handlers* (ICFP 2026), Section 4.2 (rebinding, Fig. 17–19) with a widened
global store. It is an abstract definitional interpreter, not Datalog, and it lives next to the
0-CFA `solver` in `src/Analysis.flix`.

```
Hmcfa.analyze(m, h, prog)  : Result   // context-sensitive store, callees, unhandled ops
Hmcfa.projectResult(r)     : Vector[(value, var)]   // same orientation as PosFun
Hmcfa.hmcfa(m, h, prog)    = projectResult(analyze(m, h, prog))
testingH(n, m, h)          // Main.flix: run on examples/example<n>.flix
```

`m` is the call-site sensitivity (length of `tk`) and `h` the handler/delimiter sensitivity
(length of `tmk`). The paper names the instance H(h, m).

## Paper → code

| paper | code |
| --- | --- |
| label `l` | the unique ANF let binder of the site (`let t = f(a)`, `let t = E.op(a)`, `let t = h(thunk)`, `let t = k(v)`) |
| `τ = (τk, τmk)` | `Time(List[String], List[(String, List[String])])` |
| `⌊l : τk⌋m`, `⌊(l, τk) : τmk⌋h` | `tick`, `push` |
| `(x, τ)` | `VAddr(x, τ)` |
| closure `(x, e, τ)` | `Clo(label, τ)` (body looked up by label), `TopFun(label)` for top-level defs |
| `(h, τh, l, aκ)` | `Kont(handler, τh, l, aκ)` |
| `LetFrame (y, e, τ)` | `LetF(y, τ)`, rest of the body looked up by `y` |
| op-site frame `(l, τ)` | `OpF(l)` in a `TFrame` |
| handler frame `(h, τh, l)` | `HandF(h, τh, l)` |
| `OpInfo (op, av, ψτ)` | `OpInfo(op, do-site, τ)`, args at `VAddr("<do-site>#i", τ)` |
| `KAddr = TFrame × OpInfo` | `KA(TFrame, OpInfo)` / `KEnd` |
| suspended op `(o, ψτ, aκ)` | `Susp(o, ψτ, aκ)` |
| `⇓eval` / `⇓evalc` / `⇒cont` / `⇓handle` / `⇓apply` | `evalSeq`/`evalBody` / `evalc`+`applyDen` / `cont` / `handle` / `applyK` |
| `rebind(xs, τ, τ')` | `rebind`, free-variable lists precomputed per function, let-rest and rule |

The rules are in the same order as the paper:
- eval-handler is `runHandler`. The body (the thunk) runs at `([], ⌊(l, τk) : τmk⌋h)`, and the result is handled at the install time.
- app-kont applies the continuation at `⌊(l, ⌊l:τk⌋m) : τmk⌋h` and handles it at `(⌊l:τk⌋m, τmk)`.
- apply-restore restores `τk` from the frame and defers rebinding to `cont`.
- apply-restore-handle reinstalls the handler, with the frame's `τk` pushed onto `τmk`.

In handle-op, the outermost (not yet allocated) frame of the suspended value gets the address
`KA(ψτ, o) ↦ aκ`. The `Kont` points at that address.

## Fixpoint

Every relation is memoized on its input configuration (`Config`: `CBody`, `CCont`, `CApply`,
`CHandle`). The memoization follows ADI's cache fixing:
- a configuration that is re-entered within one iteration returns the previous iteration's result (`cin`);
- the whole analysis is re-run from all entries until `cout == cin` and neither the value store nor the K-store grew.

## Deviations from the paper's λh

- Flix handlers have no `return` clause, so handle-return is the identity.
- Operations are n-ary. A rule's last parameter is the continuation.
- `run { e } with h` becomes `h(thunk)` after ANF. Applying a `HandlerV` therefore installs the handler around the thunk's body (eval-handler).
- Every top-level def is an entry point. Its parameters are `Unknown`, and calling `Unknown` yields `Unknown`. Values passed to unknown code are not tracked, so programs that call back from unknown code are not soundly covered.
- Ints, booleans, unit and arithmetic results are a single `Base`. `if` joins both branches.

## Observations

- The projection is a subset of the 0-CFA result on the test programs
  (`testHmcfaSubsetOfZeroCfa`). For example, in the multi-shot `example23` H(1,1) keeps `f1 = {inc}` and
  `f2 = {dec}` apart.
- **Fixed in the 0-CFA: a resumption returns the value of the run.** The 0-CFA used to take only
  `Ret(<tail of the enclosing body>, cont)` as a continuation's return. That is wrong when the
  do-site sits in a callee of the handled computation (`examples/example27.flix`,
  `deepResumeProgram`), because resuming runs the rest of the whole delimited computation and is
  handled again by the deep handler. `solver` now has `RunOf(r, h)`, and a rule that feeds a resume
  site with the values of the run sites of every handler implementing the captured operation.
- **0-CFA: operations go only to possible handlers.** The 0-CFA used to link every do-site to
  every handler implementing its operation. `solver` now derives `Handles(f, op, h)` ("an `op`
  performed directly in `f` may be caught by `h`") from the dynamic nesting of runs:
  - a run's thunk runs under its handler;
  - ops the handler does not implement (`Passes`) go on to the run site's handlers;
  - callees inherit their caller's handlers;
  - rule bodies run in the context of their handler's run site, outside the handler.

  Argument flow, the continuation → `k` link and the resume-return rule all go through
  `Handles`. This takes care of separate runs, shadowing by an inner handler, and ops performed
  in a rule body. Limitation: a continuation that escapes its rule and is resumed elsewhere
  still has the ops its handler passes on attributed to the handler's run-site context only.
- **0-CFA: no `Ret` facts for continuations.** The per-do-site `Ret(<tail of the enclosing body>,
  cont)` facts were removed. The resume rule gives the correct value, and the fact added
  spurious values when the do-site is in a callee (`inc ∈ [[r]]` in `deepResumeProgram`). The
  facts had also masked a bug in the handler-return rule, which missed thunks passed through a
  variable (`h(biglamda)`). That rule now resolves the thunk through points-to.
