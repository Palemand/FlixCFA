# Two-layer AST: implementation plan (2026-11-26)

Implements CFA-SESSION.md §4, with these decisions (they differ from the proposal):

| Decision | Choice |
|---|---|
| Deserialized (surface) AST | `Ast.SurfaceExpr` (+ new `SurfaceProgram`, `SurfaceFunDecl`) |
| Post-ANF (flat) layer | stays in `Ast` unchanged: `Program/Fragment/FunDecl/Statement/Let/Expr` (no `Anf.AProgram`) |
| Local defs | own surface case `LocalDef(name, params, defBody, body)`; ANF emits `FunDeclStm` (name bound before `defBody` → recursion renamed correctly) |
| Let inside if-branch | hoisted out of the `if` by ANF (branches atomic) — sound only while there are no effects |
| New e2e test data | inline JSON strings (dumped once with the jar, pasted in) |

Baseline before starting: `java -jar flixWithDump.jar test` → 14 pass, 1 fail
(`testDeserializeDumpFile` reads `../dslsample/...`, which does not exist on this machine;
out of scope, left as is).

Pipeline after the change:
`JSON → Deserialize → Ast.SurfaceProgram → Anf.program → Ast.Program (flat) → Analysis.solver`.
`Main.flix` and `Analysis.flix` need **no code changes** (types they use are unchanged;
`Anf.program`'s parameter type changes but `Main` just passes the deserializer result through).

---

## Step 1 — `src/Ast.flix`: finish the surface layer

Fix the WIP `SurfaceExpr` (currently its subterms are `Expr`, i.e. not recursive, and
`Lambda` carries the *flat* `FunDecl`):

```flix
mod Ast {
    // (remove the stray `use Ast.FunDecl` at the top of the module)

    // ── Surface layer: output of Deserialize, input of Anf ──
    pub enum SurfaceProgram (List[SurfaceFunDecl]) with Eq, Order, ToString

    /// name/label, params, body. Top-level defs use their name, lambdas `lam$<line>$<col>`.
    pub enum SurfaceFunDecl (String, List[String], SurfaceExpr) with Eq, Order, ToString

    pub enum SurfaceExpr with Eq, Order, ToString {
        // binding forms
        case Let (String, SurfaceExpr, SurfaceExpr)                       // let x = e1; e2
        case LocalDef (String, List[String], SurfaceExpr, SurfaceExpr)    // def g(ps) = e1; e2

        // values
        case Int (Int32)
        case Bool (Bool)
        case Var (String)
        case Unit
        case Lambda (SurfaceFunDecl)

        // compounds
        case Unary (UnOp, SurfaceExpr)
        case Binary (SurfaceExpr, BinOp, SurfaceExpr)
        case Call (SurfaceExpr, List[SurfaceExpr])
        case IfThenElse (SurfaceExpr, SurfaceExpr, SurfaceExpr)
    }

    // ── Flat layer (post-ANF): Program, Fragment, FunDecl, Statement, Let, Expr,
    //    exprToString, UnOp, BinOp — all UNCHANGED ──
}
```

Notes:
- The WIP `case FunDecl(String, List[String], Expr)` is replaced by `LocalDef` (it had no
  continuation body).
- `SurfaceProgram` holds `SurfaceFunDecl`s directly (no surface `Fragment` wrapper);
  add one later if effect declarations need it.
- Tag-name clash: `SurfaceExpr.Let`/`Int`/`Var`/… share names with `Expr` tags and the
  `Ast.Let.Let` tag. Any file that uses both layers (Anf, tests) must qualify one side
  (e.g. `Ast.SurfaceExpr.Let(...)`, or `use Ast.SurfaceExpr` + `SurfaceExpr.Let(...)`);
  never `use` both tag sets unqualified.

Checkpoint: `java -jar flixWithDump.jar check` compiles (nothing uses the new types yet).

## Step 2 — `src/Deserialize.flix`: structure-preserving

Return type of `programFromJsonFile` / `programFromJsonString` / `programFromJson`
becomes `Result[String, Ast.SurfaceProgram]`. Replace the flat-AST imports with the
surface ones (`SurfaceProgram`, `SurfaceFunDecl`, `SurfaceExpr.{…}`, `UnOp`, `BinOp`).

| Change | Detail |
|---|---|
| `defFromJson` | returns `SurfaceFunDecl(name, params, body)` with `body` from `exprFromJson` (no longer `flattenBody`) |
| `exprFromJson` gains `"Let"` | `Let(bnd.sym, exprFromJson(value), exprFromJson(body))` |
| gains `"LocalDef"` | `LocalDef(bnd.sym, paramSyms(fparams), exprFromJson(defBody), exprFromJson(body))` |
| gains `"Stm"` | fields `exps` (array) and `exp`: right fold → `Let("_stmt", e1, Let("_stmt", e2, … exp))` |
| gains `"Discard"` | field `exp`: `Let("_stmt", e, Unit)` (same meaning as today's `let _stmt = t; ()`) |
| `lambdaFromJson` | body via `exprFromJson`; result `Lambda(SurfaceFunDecl(label, params, body))` |
| delete | `flattenBody`, `stmLets` |
| retype | `cstFromJson`, `unEtaExpand`, `etaExpandTarget`, `applyCloFromJson`, `applySymFromJson`, `applySigFromJson`, `unaryFromJson`, `binaryFromJson`, `ifFromJson`: `Expr` → `SurfaceExpr` (logic unchanged) |
| doc comment | supported-subset text: Let/LocalDef/Stm/Discard are now accepted in any expression position |

Reusing the name `_stmt` for every Stm/Discard binder is fine: ANF freshens it.

## Step 3 — `src/Anf.flix`: `SurfaceProgram → Program`

Signatures:

```flix
pub def program(p: SurfaceProgram): Program
pub def expr(e: SurfaceExpr): (List[Statement], Expr)          // test wrapper; was (List[Let], Expr)
def registerTopLevel(st: St, ds: List[SurfaceFunDecl]): St
def anfFun(st: St, params: List[String], body: SurfaceExpr): (List[String], List[Statement], Expr, St)
def anfExpr(st: St, e: SurfaceExpr): (List[Statement], Expr, St)   // was List[Let]
def anfExprs(st: St, es: List[SurfaceExpr]): (List[Statement], List[Expr], St)
```

`anfExpr` returns `List[Statement]` (not `List[Let]`) because `LocalDef` emits a
`FunDeclStm`. Existing cases (`Unary`/`Binary`/`Call`/`IfThenElse`) wrap their temp
let as `LetStm(Let(t, …))`; atoms are translated tag-for-tag to the flat `Expr`.

New/changed cases (fresh-name order kept identical to today's `anfStmtList`, so existing
expected names like `x%1`, `t%2` stay the same):

```
Let(x, e1, e2):
    (s1, t1, st1) = anfExpr(st, e1)
    (x1, st2)     = nextFresh(st1, x)
    (s2, t2, st3) = anfExpr(extendEnv(st2, x, x1), e2)
    (s1 ++ [LetStm(Let(x1, t1))] ++ s2,  t2,  restoreEnv(st3, st))

LocalDef(g, ps, d, b):
    (g1, st1)          = nextFresh(st, g)
    stG                = extendEnv(st1, g, g1)          // bound BEFORE d → recursive calls renamed
    (ps1, ss, t, st2)  = anfFun(stG, ps, d)
    (s2, t2, st3)      = anfExpr(restoreEnv(st2, stG), b)
    (FunDeclStm(FunDecl(g1, ps1, ss, t)) :: s2,  t2,  restoreEnv(st3, st))

Lambda(SurfaceFunDecl(label, ps, body)):          // label kept as-is (not a binder)
    (ps1, ss, t, st1) = anfFun(st, ps, body)
    ([], Lambda(FunDecl(label, ps1, ss, t)), restoreEnv(st1, st))

IfThenElse(c, a, b): unchanged algorithm — branch statements (now possibly including
    lets/local defs from a LetExpr in a branch) are hoisted before the if:
    lc ++ la ++ lb ++ [LetStm(Let(t, IfThenElse(tc, ta, tb)))]
```

`restoreEnv(after, before) = (counter of after, env of before)` — **scoping fix**: today
the env is threaded globally, so a binder leaks out of its scope. With lets inside
branches that becomes observable for hand-written ASTs
(`if (c) { let x = 1; x } else { x }` would rename the else-`x` to the then-branch's
binder). Compiler syms are unique so real dumps were never affected; counter values and
therefore all generated names are unaffected by the fix.

`anfFun(st, ps, body)`: `anfParams` (unchanged) then `anfExpr(st1, body)`; statements and
atomic tail become the flat `FunDecl` body. `program` / `anfFrags` / `anfFragment` iterate
over `SurfaceFunDecl`s, look up the pre-registered top-level name, call `anfFun`, wrap in
`Ast.Fragment.FunDecl`, and restore the env after each def.

Delete `anfStmts`, `anfStmtList`, `anfFunBody` (superseded by `anfFun`).
`isAtomic`, `isSimple`, `isAnf` and their helpers stay as they are (they check the flat layer).

## Step 4 — `src/Analysis.flix`, `src/Main.flix`

No changes expected. Confirm by compiling. (`FunDeclStm` is still produced, for local defs,
so `collectFactsStm`'s case stays live.)

## Step 5 — tests

Shared caveat: tests that build both layers must qualify one tag set (see Step 1).

**`test/TestAnf.flix`** — inputs become surface ASTs; expected flat outputs unchanged:

| Test | New input |
|---|---|
| `testAnfArith`, `testAnfIf`, `testAnfCallArgs` | `SurfaceProgram(SurfaceFunDecl(name, params, <same expr>) :: Nil)` |
| `testAnfShadowing` | body `Let("x", Int(1), Let("x", Int(2), Var("x")))` |
| `testAnfUnary` | expected lets become `LetStm(Let(...))` |
| `testAnfLambda` | body `Let("f", Lambda(SurfaceFunDecl("lam$1$1", "y" :: Nil, Binary(Var("y"), Add, Int(1)))), Let("a", Call(Var("f"), Int(5) :: Nil), Var("a")))`; drop `assertFalse(Anf.isAnf(input))` (input is no longer a flat `Program`, so it doesn't type-check) |

New:
- `testAnfLetInIf` — `def foo() = if (true) { let x = 4; x } else { 2 }` →
  `foo%0(): let x%1 = 4; let t%2 = if true then x%1 else 2; t%2`, and `isAnf` holds.
- `testAnfLetScope` — `def s(x) = if (true) { let x = 1; x } else { x }` →
  `s%0(x%1): let x%2 = 1; let t%3 = if true then x%2 else x%1; t%3` (fails without `restoreEnv`).
- `testAnfLocalDefRec` — `def m() = { def g(n) = g(n); g(1) }` →
  `m%0(): FunDeclStm(g%1(n%2): let t%3 = g%1(n%2); t%3); let t%4 = g%1(1); t%4`
  (the recursive call must be `g%1`, not `g`).

**`test/TestDeserialize.flix`** — expected values become surface ASTs:
- `Small`: `SurfaceProgram(SurfaceFunDecl("add", "x$1" :: "y$2" :: Nil, Binary(...)) :: Nil)`
- `DropsUnitParam`: `SurfaceFunDecl("entry", Nil, Int(3))`
- `LetDefReference`: body `Let("f$4502", Var("foo"), Call(Var("f$4502"), Int(3) :: Nil))`
- `LetDefReferenceCurried`: body `Let("f$4502", Var("add"), Var("f$4502"))`
- `KeepsUserLambda`: body `Let("h$3650", Lambda(SurfaceFunDecl("lam$10$13", "x$3654" :: Nil, Call(Var("foo"), Var("x$3654") :: Nil))), Call(Var("h$3650"), Int(1) :: Nil))`
- `Unsupported`: unchanged (Match must still be rejected).
- `DumpFile`: only the name extraction changes (`SurfaceFunDecl(n, _, _)`); still fails
  here for the missing `../dslsample` file.

New (JSON dumped once from a scratch Flix project with
`java -jar flixWithDump.jar check --Xdump-ast`, pasted inline; expected syms taken from
that dump, not guessed):
- `testDeserializeLetInIf` — `def foo(): Int32 = if (true) { let x = 4; x } else { 2 }`
  → `IfThenElse(Bool(true), Let(x$…, Int(4), Var(x$…)), Int(2))`; also `isAnf(Anf.program(p))`.
  (This is exactly the input that fails today with `unsupported expression kind [kind=Let…]`.)
- `testDeserializeLocalDef` — a recursive local def, e.g.
  `def m(): Int32 = { def g(n: Int32): Int32 = if (n <= 0) 0 else g(n - 1); g(3) }`
  → `LocalDef(g$…, n$… :: Nil, …, Call(Var(<ApplyLocalDef target>), Int(3) :: Nil))`.
  Check in the dump that the `ApplyLocalDef` target string equals `bnd.sym`; if it does not,
  that is a pre-existing deserializer bug to fix (references wouldn't join the binder).
- `testDeserializeStm` — a body with a statement sequence (`f(); 1`-style Stm, and a
  `discard e;` if 0.79 dumps it as `Discard`) → nested `Let("_stmt", …)`.

**`test/TestAnalysis.flix`** — keep `testPosFunLetAliasOrder` (input rewritten as surface:
`foo` body `Int(42)`, `bar` body `Let("f", Var("foo"), Let("r", Call(Var("f"), Int(1) :: Nil), Var("r")))`;
names `foo%0`, `f%2` unchanged). Add one solver test where a function value bound by a
let **inside an if-branch** flows to a callee's parameter (e.g. `if (true) { let g = inc; bar(g) } else { bar(dec) }`):
assert `inc` and `dec` labels ∈ `[[bar's param]]`; compute the exact `%n` names from an
actual run before hard-coding them.

## Step 6 — verification

1. `java -jar flixWithDump.jar test`: everything passes except the pre-existing
   `testDeserializeDumpFile` (missing `../dslsample`).
2. `java -jar flixWithDump.jar run` (Main.testing on `build/asts/json/examples/example3.flix.json`)
   still prints `PosFun(inc%1, f$30816%4)` and `PosFun(dec%2, f$30816%4)` (fresh-name order
   is unchanged, so the names should be identical).
3. Dump a let-in-if example to JSON and run it through `run_json`: it should deserialize,
   normalize, and solve without error.

## Step 7 — docs

Update CFA-SESSION.md §4/§6 (implemented, with the decision table above) and the mapping
table in AST-ANF.md §1.3 (Let/LocalDef/Stm/Discard → surface constructors; `flattenBody` gone).

## Known limitations

- Hoisting branch lets/calls makes both branches' work look unconditional. That's fine
  for flow-insensitive 0-CFA with no effects, but has to be revisited for effects (README step 3)
  and for a CFG.
- `testDeserializeDumpFile` depends on a sibling directory that only exists on another machine.
