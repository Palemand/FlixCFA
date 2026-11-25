///
/// ANF normalization for the DSL AST.
///
/// `program` transforms a program so that:
///   1. every binder (def name, parameter, let, local def) has a globally unique name
///      (alpha-renaming: binders become `<orig>%<n>`, temporaries `t%<n>`);
///      lambda labels (`lam$<line>$<col>`) are already unique and are kept as-is --
///      they are not binders, so they are never freshened nor added to the env;
///   2. every `FunDecl` body is a list of statements followed by an atomic tail
///      (atomic = Int | Bool | Var | Unit | Lambda);
///   3. every let rhs is simple: atomic, or Unary/Binary/Call/IfThenElse
///      whose immediate subexpressions are all atomic.
///
/// The state threaded through the recursion is a pair `(counter, env)` where
/// `env` maps original variable names to their fresh names. Free variables
/// (e.g. references to top-level defs) pass through unchanged.
///
pub mod Anf {

    use Ast.{Program, Fragment, FunDecl, Statement, Let, Expr, UnOp, BinOp}
    use Ast.Program.Program
    use Ast.FunDecl.FunDecl
    use Ast.Let.Let
    use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse}
    use Ast.Statement.{LetStm, FunDeclStm}

    /// A normalization state: fresh-name counter and renaming environment.
    type alias St = (Int32, Map[String, String])

    /// Returns a fresh name derived from `base`, advancing the counter.
    def nextFresh(st: St, base: String): (String, St) =
        let (n, env) = st;
        (base + "%" + Int32.toString(n), (n + 1, env))

    /// Extends the renaming environment with `old -> ren`.
    def extendEnv(st: St, old: String, ren: String): St =
        let (n, env) = st;
        (n, Map.insert(old, ren, env))

    /// Looks up the fresh name of `x`; free variables pass through unchanged.
    def lookup(env: Map[String, String], x: String): String =
        match Map.get(x, env) {
            case Some(y) => y
            case None    => x
        }

    ///
    /// Normalizes a whole program to ANF.
    ///
    pub def program(p: Program): Program =
        let Program(frags) = p;
        let st0 = registerTopLevel((0, Map.empty()), frags);
        let (out, _) = anfFrags(st0, frags);
        Program(out)

    /// Pre-registers every top-level def name with a fresh name in the env, so
    /// that references to top-level defs (which use the same plain name, e.g.
    /// ApplyDef targets) are renamed consistently with their FunDecl binder.
    def registerTopLevel(st: St, frags: List[Fragment]): St =
        match frags {
            case Nil => st
            case Ast.Fragment.FunDecl(FunDecl(name, _, _, _)) :: rest =>
                let (name1, st1) = nextFresh(st, name);
                registerTopLevel(extendEnv(st1, name, name1), rest)
        }

    /// Convenience wrapper for tests: normalize a single expression.
    pub def expr(e: Expr): (List[Let], Expr) =
        let (lets, t, _) = anfExpr((0, Map.empty()), e);
        (lets, t)

    def anfFrags(st: St, frags: List[Fragment]): (List[Fragment], St) =
        match frags {
            case Nil => (Nil, st)
            case f :: rest =>
                let (f1, st1) = anfFragment(st, f);
                let (rest1, st2) = anfFrags(st1, rest);
                (f1 :: rest1, st2)
        }

    def anfFragment(st: St, frag: Fragment): (Fragment, St) =
        match frag {
            case Ast.Fragment.FunDecl(FunDecl(name, params, stmts, tail)) =>
                let (_, env) = st;
                let name1 = lookup(env, name);
                let (params1, stmts1, tail1, st2) = anfFunBody(st, params, stmts, tail);
                (Ast.Fragment.FunDecl(FunDecl(name1, params1, stmts1, tail1)), st2)
        }

    /// Normalizes the params/stmts/tail of a `FunDecl` body; fresh param names,
    /// then the statement list and tail. The env must already contain the binders.
    def anfFunBody(st: St, params: List[String], stmts: List[Statement], tail: Expr): (List[String], List[Statement], Expr, St) =
        let (params1, st1) = anfParams(st, params);
        let (stmts1, tail1, st2) = anfStmts(st1, stmts, tail);
        (params1, stmts1, tail1, st2)

    /// Renames each parameter to a fresh name; the resulting env maps old -> new.
    def anfParams(st: St, params: List[String]): (List[String], St) =
        match params {
            case Nil => (Nil, st)
            case p :: ps =>
                let (p1, st1) = nextFresh(st, p);
                let (ps1, st2) = anfParams(st1, ps);
                let (n, env) = st2;
                (p1 :: ps1, (n, Map.insert(p, p1, env)))
        }

    /// Normalizes a statement list followed by a tail expression.
    /// Returns the flattened statements, the (atomic) tail, and the final state.
    def anfStmts(st: St, stmts: List[Statement], tail: Expr): (List[Statement], Expr, St) =
        let (out, st1) = anfStmtList(st, stmts);
        let (lets, tail1, st2) = anfExpr(st1, tail);
        (out ++ List.map(l -> LetStm(l), lets), tail1, st2)

    def anfStmtList(st: St, stmts: List[Statement]): (List[Statement], St) =
        match stmts {
            case Nil => (Nil, st)
            case LetStm(Let(x, e)) :: rest =>
                let (lets, t, st1) = anfExpr(st, e);
                let (x1, st2) = nextFresh(st1, x);
                let (rest1, st3) = anfStmtList(extendEnv(st2, x, x1), rest);
                (List.map(l -> LetStm(l), lets) ++ (LetStm(Let(x1, t)) :: Nil) ++ rest1, st3)
            case FunDeclStm(FunDecl(name, fdParams, fdStmts, fdTail)) :: rest =>
                let (name1, st1) = nextFresh(st, name);
                let (params1, stmts1, tail1, st2) = anfFunBody(extendEnv(st1, name, name1), fdParams, fdStmts, fdTail);
                let (rest1, st3) = anfStmtList(extendEnv(st2, name, name1), rest);
                (FunDeclStm(FunDecl(name1, params1, stmts1, tail1)) :: rest1, st3)
        }

    ///
    /// Normalizes an expression to a list of lets plus an atomic tail.
    /// Compound expressions (Unary/Binary/Call/IfThenElse) are bound to a fresh temporary.
    ///
    def anfExpr(st: St, e: Expr): (List[Let], Expr, St) =
        match e {
            case Int(_)  => (Nil, e, st)
            case Bool(_) => (Nil, e, st)
            case Unit    => (Nil, e, st)
            case Var(x)  =>
                let (_, env) = st;
                (Nil, Var(lookup(env, x)), st)
            case Lambda(FunDecl(label, params, stmts, tail)) =>
                // The label is already unique and is not a variable binder:
                // keep it as-is, freshen only the params/body.
                let (params1, stmts1, tail1, st1) = anfFunBody(st, params, stmts, tail);
                (Nil, Lambda(FunDecl(label, params1, stmts1, tail1)), st1)
            case Unary(op, e1) =>
                let (lets1, t1, st1) = anfExpr(st, e1);
                let (v, st2) = nextFresh(st1, "t");
                (lets1 ++ (Let(v, Unary(op, t1)) :: Nil), Var(v), st2)
            case Binary(e1, op, e2) =>
                let (l1, t1, s1) = anfExpr(st, e1);
                let (l2, t2, s2) = anfExpr(s1, e2);
                let (v, s3) = nextFresh(s2, "t");
                (l1 ++ l2 ++ (Let(v, Binary(t1, op, t2)) :: Nil), Var(v), s3)
            case Call(f, args) =>
                let (lf, tf, s1) = anfExpr(st, f);
                let (la, ta, s2) = anfExprs(s1, args);
                let (v, s3) = nextFresh(s2, "t");
                (lf ++ la ++ (Let(v, Call(tf, ta)) :: Nil), Var(v), s3)
            case IfThenElse(c, a, b) =>
                let (lc, tc, s1) = anfExpr(st, c);
                let (la, ta, s2) = anfExpr(s1, a);
                let (lb, tb, s3) = anfExpr(s2, b);
                let (v, s4) = nextFresh(s3, "t");
                (lc ++ la ++ lb ++ (Let(v, IfThenElse(tc, ta, tb)) :: Nil), Var(v), s4)
        }

    /// Normalizes a list of expressions; every returned tail is atomic.
    def anfExprs(st: St, es: List[Expr]): (List[Let], List[Expr], St) =
        match es {
            case Nil => (Nil, Nil, st)
            case e :: rest =>
                let (l1, t1, s1) = anfExpr(st, e);
                let (ls, ts, s2) = anfExprs(s1, rest);
                (l1 ++ ls, t1 :: ts, s2)
        }

    ///
    /// Returns true if `e` is atomic (Int | Bool | Var | Unit | Lambda).
    ///
    pub def isAtomic(e: Expr): Bool =
        match e {
            case Int(_)    => true
            case Bool(_)   => true
            case Var(_)    => true
            case Unit      => true
            case Lambda(_) => true
            case _         => false
        }

    ///
    /// Returns true if `e` is simple: atomic, or a compound whose
    /// immediate subexpressions are all atomic.
    ///
    pub def isSimple(e: Expr): Bool =
        if (isAtomic(e)) true
        else match e {
            case Unary(_, e1)         => isAtomic(e1)
            case Binary(e1, _, e2)   => isAtomic(e1) and isAtomic(e2)
            case Call(f, args)       => isAtomic(f) and List.forAll(isAtomic, args)
            case IfThenElse(c, a, b) => isAtomic(c) and isAtomic(a) and isAtomic(b)
            case _                    => false
        }

    ///
    /// Validator: true if the program satisfies the ANF invariants
    /// (unique binder names, simple let rhs, atomic tails).
    ///
    pub def isAnf(p: Program): Bool =
        let Program(frags) = p;
        let binders = List.foldLeft((acc, f) -> acc ++ fragBinders(f), Nil, frags);
        allDistinct(binders) and List.forAll(fragAnfOk, frags)

    def allDistinct(xs: List[String]): Bool =
        let s = List.foldLeft((acc, x) -> Set.insert(x, acc), Set.empty(), xs);
        Set.size(s) == List.length(xs)

    def fragBinders(f: Fragment): List[String] =
        match f {
            case Ast.Fragment.FunDecl(FunDecl(name, params, stmts, _)) =>
                name :: params ++ List.foldLeft((acc, st) -> acc ++ stmtBinders(st), Nil, stmts)
        }

    def stmtBinders(s: Statement): List[String] =
        match s {
            case LetStm(Let(x, _)) => x :: Nil
            case FunDeclStm(FunDecl(name, params, stmts, _)) =>
                name :: params ++ List.foldLeft((acc, st) -> acc ++ stmtBinders(st), Nil, stmts)
        }

    def fragAnfOk(f: Fragment): Bool =
        match f {
            case Ast.Fragment.FunDecl(fd) => funDeclAnfOk(fd)
        }

    /// Full check of an expression: simple rhs shape, and any lambda bodies are ANF too.
    def exprAnfOk(e: Expr): Bool =
        match e {
            case Lambda(fd)          => funDeclAnfOk(fd)
            case Unary(_, e1)        => isAtomic(e1) and exprAnfOk(e1)
            case Binary(e1, _, e2)   => isAtomic(e1) and exprAnfOk(e1) and isAtomic(e2) and exprAnfOk(e2)
            case Call(f, args)       => isAtomic(f) and exprAnfOk(f)
                                           and List.forAll(x -> isAtomic(x) and exprAnfOk(x), args)
            case IfThenElse(c, a, b) => isAtomic(c) and exprAnfOk(c)
                                           and isAtomic(a) and exprAnfOk(a)
                                           and isAtomic(b) and exprAnfOk(b)
            case _                    => isAtomic(e)
        }

    /// A tail must be atomic (a lambda tail must additionally have an ANF body).
    def tailAnfOk(e: Expr): Bool =
        if (not isAtomic(e)) false
        else match e {
            case Lambda(fd) => funDeclAnfOk(fd)
            case _           => true
        }

    def funDeclAnfOk(fd: FunDecl): Bool =
        let FunDecl(_, _, stmts, tail) = fd;
        List.forAll(stmtAnfOk, stmts) and tailAnfOk(tail)

    def stmtAnfOk(s: Statement): Bool =
        match s {
            case LetStm(Let(_, e)) => exprAnfOk(e)
            case FunDeclStm(fd)     => funDeclAnfOk(fd)
        }
}
