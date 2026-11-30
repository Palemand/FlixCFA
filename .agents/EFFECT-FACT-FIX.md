# Effect facts: handler returns, rule tails, bound handlers

Four fixes in `src/Analysis.flix`, three tests in `test/TestAnalysis.flix`.
`check` clean, `test` 34/34 pass.

1. **`handlerReturns` is gone.** It matched a handler used as a callee and copied the thunk's
   tail into `Ret(·, handler)`, so a handler reaching the run through a binder was missed.
   Replaced by one rule: a handler returns its thunk's return —
   `Call(c), Callee(c, g), PosFun(h, g), OpImpl(h, op, k), Actual(c, lam, 0), Ret(r, lam)
   ⇒ PosFun(o, c)`. `Let` now also records a handler RHS (`let h = handler …; h(thunk)`).
2. **A rule body is walked with the rule's own tail.** A do-site inside a rule body used to
   get `Ret(<run result>, cont)` instead of `Ret(<rule tail>, cont)`; the docstring already
   claimed rules reset the tail. Imprecision, not unsoundness.
3. **`res` is gone from `collectFactsExpr`.** The body walkers (`collectFactsFDecl`,
   `collectFactsOpImpl`) own the tail; `collectFactsStm` takes it as `tail`. One parameter
   less threaded through eight call sites.
4. Comments: `Ret/2` now says "return of any callable (function, lambda, handler,
   continuation)", and `collectFactsOpImpl` says why the abortive `Ret` names the handler.

New tests: `testPosFunRunCompletedWithoutOp` (the case only the deleted function covered),
`testPosFunHandlerBoundByLet`, `testRuleBodyContinuationReturnsRuleTail`.

Still open: `Ret(ruleTail, rule)` is missing, so a first-class operation application
(`let x = MyEff.inc; x(2)`) produces no value.
