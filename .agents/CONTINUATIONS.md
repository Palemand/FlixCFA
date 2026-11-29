# Continuations in effect handlers — discussion notes (2026-11-29)

Branch `Effects`. This is the *discussion* only: the question, what the real compiler does, why the
proposed transformation is the wrong lever, and what we decided to model instead. No implementation.

## 1. The question

Proposal under consideration: when we hit `run { … } with handler`, split the handled function `f` at
each operation call into a prefix (up to the call) and a rest, and let the handler call the rest as a
continuation. Does that work, and is it how `../CFAFlix` does it?

Two answers: **not what Flix does**, and **not what our analysis needs** — for a flow-insensitive
value-flow CFA the split is semantically a no-op.

## 2. How the Flix compiler actually models continuations

Continuations are **runtime data**, never AST structure. No phase splits an expression at an operation
site; `ApplyOp` is a leaf node in every AST and `run … with` stays one node with N rules. The
continuation is simply the **last formal parameter of a handler rule**, typed like an ordinary arrow,
and it reaches the backend as an ordinary one-argument closure.

| Notion | Realisation |
|---|---|
| operation call | build a *suspension* record (effect symbol, closure over the evaluated arguments, captured frames, next handler) and **return it from the current method** |
| "the rest of the function" | a program counter plus a `switch`, re-entered by a frame-apply method after locals are restored from fields |
| captured environment | a shallow `copy()` of the function object (which is simultaneously its own closure, frame and state struct) |
| the continuation | a **frame list** (one entry per activation between the `do` and the handler) plus a pointer to the next handler's resumption |
| `k` in the handler body | a generated subclass of the one-argument closure class, so calling it is an ordinary closure call |

```
A.  SUSPEND — the do site builds a value and returns normally

      f:  let y = E.op(10);  rest-of-f
                │  pc point (operand stack empty — that is what the binder phase buys)
                ▼
      Suspension { effSym = "E", effOp = args captured now,
                   prefix = [ f.copy @ pc1 ] , resumption = none }
                │ returns as an ordinary value, not an exception
                ▼
      caller (non-tail call site, also a pc point): push( caller.copy @ pc2 )
                ▼                                        one frame per activation
      caller … caller …

B.  MATCH — the innermost run whose effect symbol matches

      yes:  frames := reverseOnto(prefix, inherited)      innermost frame first
            r := ResumptionCons { sym, handler = rule closure, frames, tail = next resumption }
            rule closure invoked with (10, wrapper(r))    ← k is an ordinary 1-arg closure
      no:   pass up, re-wrapped with an empty prefix and r as the next resumption

C.  RESUME — the handler calls k

      k(v)  =  install handler around {  reload locals of frames.head, jump to pc, result := v  }
               → "let y = v; rest-of-f" runs and returns a Result
      Result = Value | Thunk | Suspension
        Value      → pop one frame, feed it the value   (per-value trampoline)
        Suspension → the rest performed another operation: back to A
        frames exhausted → value of the whole run block
```

Consequences that matter for us:

- **The resume point is a pc label in the same method.** A "rest of `f`" exists only as an index, not
  as a function.
- **A continuation is a stack, not a suffix.** One frame is pushed per activation while the suspension
  travels up, so resuming at depth *n* must also complete the *n−1* callers below the `do`. It also
  chains outward across nested runs (`tail`), re-installing each enclosing handler.
- **A resume point is every call site**, not only `do` sites: the binder phase counts `do`, all
  non-tail calls, and try-with. Everything is let-bound maximally so the operand stack is empty there.
- **Abortive handler** (returns without calling `k`): the rule's value *is* the value of the run block
  and the captured frames are simply garbage — nothing is unwound, because nothing was on a stack.
- **Multi-shot caveat**: frames are copies of the same function object, so the compiler refuses to
  turn a self-recursive tail call in a control-impure function into a self-tail-call (a second resume
  would see state mutated by the first).
- **Nothing is specialised per call site**: the resumption formal is renamed along with the rest of the
  signature, and rules/continuations become closures like any other parameter.

## 3. Does "split `f` at the operation call" work?

As an analysis it is a legitimate technique, but it is the wrong lever here:

1. **It models the wrong continuation.** `k` is the rest of the *handled computation*, not the rest of
   `f`. If the `do` happens at depth 2, resuming must also complete the caller.
2. **Then every call site must be split too**, inside the whole handled region, and the handler chain
   must be threaded — otherwise resuming loses the intermediate frames.
3. **Sequencing and loops**: two `do`s in one body need repeated nested splits, a `do` in a loop needs
   recursive rest-functions. That is a full defunctionalisation pass.
4. **Prerequisite**: handler rule bodies currently live inside the handler expression, so they would
   have to be lifted to top-level function declarations first.
5. **No payoff for value flow**: the rest of the function uses the same variables, whose flow the
   existing `let`/formal/actual/return rules already compute. Splitting re-derives identical edges
   through fresh labels.

## 4. Options considered

| Option | What it is | Verdict |
|---|---|---|
| 1. Dispatch + continuation-as-value | The operation name is a dispatch target with one entry per handler rule; each do-site mints a one-formal continuation value that flows into the rules' resumption parameter | **Chosen.** Fits the existing function/lambda model exactly, no AST surgery |
| 2. Name the rest lexically | Additionally link each continuation to the *next* do-site in the same statement list (or to the function's return), giving the "rest of the computation" edges without duplicating any body | Optional cheap upgrade; it is what makes effect loops visible |
| 3. Real split / defunctionalisation | CPS-style prefix + rest functions | Only if we later want context sensitivity, abortive-handler reachability, escape or multi-shot modelling |

## 5. Consequences for the MVP (context-insensitive, no label interpolation)

- **Operation = interface dispatch.** A do-site is an ordinary call whose callee is the operation *name*;
  every handler rule for that operation is a possible target (like a lambda with several bodies). This
  alone produces the `function → operation → handler rule` chain we want in the graph.
- **The continuation is just a value with one formal parameter**, minted per do-site. Because it is a
  function value, the existing call rule resolves `k(v)` inside a rule body with no new machinery.
- **Two directions are inverted relative to a normal call**: the resumed argument flows into the do
  expression's value, and the *run block's* value flows out as the result of the `k` application.
- **No string interpolation in the rules.** Every label (handler, rule, continuation) is minted during
  naming/ANF where fresh names already come from, and the relation between labels is carried by plain
  fact fields instead of concatenated names.
- **The handler is modelled as a callable that applies its thunk argument**, mirroring the compiler's
  own lowering (`λhandlerBody. runWith(handlerBody(), rules)`). Without it the run body floats
  unattached in the graph.
- **Handler rules stay context-insensitive**: both hand-written handlers of the same effect are targets
  of both do-sites. `examples/example17.flix` already encodes "effects point to all handlers" as
  intended behaviour.

## 6. Worked example

```
eff MyEff { def inc(x: Int32): Int32 }
def foo(): Int32 = run { MyEff.inc(4) } with handler MyEff { … }   // body omitted
def bar(): Int32 = same, second handler
```

After naming, `foo` owns a handler value, a thunk for the run body, a binder for the do result, a
continuation stub (formal = that binder, body = the run's result) and a rule with parameters
`(x, k)`; same for `bar`.

Call graph:

```
  foo ──► handler@foo ──► thunk@foo ──► ┌ inc@foo ┐        (dispatch via MyEff.inc)
                                        └ inc@bar ┘
  bar ──► handler@bar ──► thunk@bar ──► ┌ inc@foo ┐
                                        └ inc@bar ┘

  resume edges, all four because k is pooled across handlers:
    inc@foo ──► cont@foo      inc@foo ──► cont@bar
    inc@bar ──► cont@foo      inc@bar ──► cont@bar

  cont@foo ──► value of foo's run result        cont@bar ──► value of bar's run result
```

Value flow:

- the operation name is a value, and each rule is a value of it;
- `4` flows into both rules' `x`;
- both continuations flow into both rules' `k`;
- each resumed argument (`x + 1`) flows into the do-site binder of the matching continuation;
- the rules' return values flow into the do-site value (this also covers the abortive case, where the
  rule's value *is* the run's value);
- the do-site value flows out of the thunk, hence into the run's result, hence is the result of every
  `k` application — closing a value cycle, which is exactly the handler-loop fixpoint.

The four crossed resume edges are the visible cost of context insensitivity; per-run-site refinement
later would trim them to two, using the call graph we already have (keep only rules whose `run` is
reachable from the do-site's enclosing thunk) — one reachability pass, not a new analysis.

## 7. Gaps found in the current analysis while doing this

- **Effects are currently dead.** The run block is desugared into an application of the handler value,
  but the callee label is the handler's printed form, which matches no function declaration: the run
  result gets no incoming flow and no rule is reachable from a do-site.
- **The existing interpolation rule** links every rule label to every operation name, merging all
  operations into one blob.
- **Stale comment** in the ANF pass: hoisting surface `let`s out of branches is described as sound "while
  the language has no effects". It is still an over-approximation, but it is no longer order-preserving,
  which matters if we add the "next do-site" successor edges of Option 2.
- **No handler coverage in `test/TestAnalysis.flix`** (it only exercises let/if/lambda cases).

## 8. Verified / not verified

The compiler-side findings are from reading `../CFAFlix` (binding phase, handler install, resumption
classes, lowering, closure conversion, typer constraint for the resumption parameter). The current
analysis behaviour in §7 is from reading `src/Analysis.flix` / `src/Anf.flix`, not from a run: executing
the compiler jar was blocked by the approval policy in this session, so none of the above was exercised
end to end.
