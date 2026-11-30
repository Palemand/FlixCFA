# FlixCFA
## Plan
1. Make Ast representation natively in Flix
    * Start without effects
    * Let binding
    * functions as values
2. Sketch Datalog solver for this subset of flix (no effects)
3. Consider how to formulate effects on top of the previous CFA
    * Sketch out how effects will change an analysis on an example program
    * Find out what the Ast needs
    * Formulate datalog constraints
    * Context sensitive?
4. Tests! (Mby ai)

## Report
Sketches while we go
* The 0-CFA as SPA-style constraints (tokens, `⟦·⟧`, conditional constraints, possible
  handlers `H_op(f)`), with a worked example: [.agents/CFA-CONSTRAINTS.md](.agents/CFA-CONSTRAINTS.md)
* HMCFA (handler m-CFA, ICFP 2026) and how it compares to the 0-CFA:
  [.agents/HMCFA.md](.agents/HMCFA.md)
