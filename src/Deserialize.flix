///
/// Deserializer from the Flix compiler's `--Xdump-ast` JSON output to the DSL AST.
///
/// The dump (see ../CFAFlix/main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala)
/// is the TypedAst after the Dependencies phase, one JSON file per user source file at
/// `build/asts/json/<cwd-relative source path>.json`:
///   - top level: `{"source": ..., "defs": [...]}`
///   - def:  `{"name", "fparams": [{"sym", "name", ...}], "body", ...}`
///   - expr: `{"kind", "type", "eff", "loc", ...per-case fields...}`
/// Vars/binders carry `"sym"` = `"name$id"` (unique per binding) -- used directly as
/// DSL variable names, so alpha-renaming is already done by the compiler.
/// Lambdas carry no sym; they get a unique label `lam$<line>$<col>` minted from
/// their source `loc` (unique per source position).
///
/// Supported subset: Cst, Var, Lambda, ApplyClo, ApplyDef, ApplyLocalDef, ApplySig
/// (operators), Unary/Binary (bool ops), IfThenElse, Ascribe, Let, LocalDef, Stm,
/// Discard. Anything else (match, tags, tuples, records, effects, channels, ...)
/// is a hard error naming the kind and source location.
///
mod Deserialize {

    import java.nio.file.Files
    import java.nio.file.Paths
    import java.io.IOException

    use Util.Json.Json
    use Util.Json.Json.{JArray, JObject, JString, JBool, JNumber}
    use Result.{Ok, Err}
    use Option.{Some, None}
    use Ast.{Program, Fragment, FunDecl, Statement, Let, Expr, UnOp, BinOp}
    use Ast.Program.Program
    use Ast.FunDecl.FunDecl
    use Ast.Let.Let
    use Ast.Expr.{Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse}
    use Ast.Statement.{LetStm, FunDeclStm}

    ///
    /// Reads and deserializes a dumped-AST JSON file.
    ///
    pub def programFromJsonFile(path: String): Result[String, Program] \ IO =
        try {
            let bytes = Files.readAllBytes(Paths.get(path));
            programFromJsonString(String.fromBytes(Array.toVector(bytes)))
        } catch {
            case _: IOException => Err("cannot read file: " + path)
        }

    ///
    /// Parses a JSON string and deserializes it.
    ///
    pub def programFromJsonString(s: String): Result[String, Program] =
        match Util.Json.parse(s) {
            case Err(_) => Err("invalid JSON")
            case Ok(j)  => programFromJson(j)
        }

    ///
    /// Deserializes an already-parsed JSON value.
    ///
    pub def programFromJson(j: Json): Result[String, Program] =
        andThen(arrField(j, "defs"), defs ->
            mapR(ds -> Program(ds), mapM(defFromJson, Vector.toList(defs))))

    // ── Result helpers ──────────────────────────────────────────────

    def andThen(r: Result[String, a], f: a -> Result[String, b]): Result[String, b] =
        match r {
            case Ok(x)  => f(x)
            case Err(e) => Err(e)
        }

    def mapR(f: a -> b, r: Result[String, a]): Result[String, b] =
        match r {
            case Ok(x)  => Ok(f(x))
            case Err(e) => Err(e)
        }

    def r2(r1: Result[String, a], r2: Result[String, b]): Result[String, (a, b)] =
        match r1 {
            case Err(e) => Err(e)
            case Ok(x)  => match r2 {
                case Err(e) => Err(e)
                case Ok(y)  => Ok((x, y))
            }
        }

    def r3(ra: Result[String, a], rb: Result[String, b], rc: Result[String, c]): Result[String, (a, (b, c))] =
        match r2(ra, rb) {
            case Err(e)     => Err(e)
            case Ok((x, y)) => match rc {
                case Err(e) => Err(e)
                case Ok(z)  => Ok((x, (y, z)))
            }
        }

    /// Maps a Result-producing function over a list, failing fast.
    def mapM(f: a -> Result[String, b], xs: List[a]): Result[String, List[b]] =
        match xs {
            case Nil => Ok(Nil)
            case x :: rest =>
                match f(x) {
                    case Err(e) => Err(e)
                    case Ok(y)  => mapR(ys -> y :: ys, mapM(f, rest))
                }
        }

    // ── JSON accessors ──────────────────────────────────────────────

    def asObj(j: Json): Result[String, Map[String, Json]] =
        match j {
            case JObject(m) => Ok(m)
            case _          => Err("expected JSON object")
        }

    def field(j: Json, k: String): Result[String, Json] =
        andThen(asObj(j), m ->
            match Map.get(k, m) {
                case Some(v) => Ok(v)
                case None    => Err("missing field '" + k + "'")
            })

    def fieldAs(j: Json, k: String, f: Json -> Result[String, a]): Result[String, a] =
        andThen(field(j, k), f)

    def strField(j: Json, k: String): Result[String, String] =
        fieldAs(j, k, v -> match v {
            case JString(s) => Ok(s)
            case _          => Err("field '" + k + "' is not a string")
        })

    def arrField(j: Json, k: String): Result[String, Vector[Json]] =
        fieldAs(j, k, v -> match v {
            case JArray(a) => Ok(a)
            case _         => Err("field '" + k + "' is not an array")
        })

    def kindOf(j: Json): Result[String, String] = strField(j, "kind")

    def locStr(j: Json): String =
        match field(j, "loc") {
            case Ok(l)  => Util.Json.toCompactString(l)
            case Err(_) => "?"
        }

    def errAt(j: Json, msg: String): Result[String, a] =
        match kindOf(j) {
            case Ok(k)  => Err(msg + " [kind=" + k + ", loc=" + locStr(j) + "]")
            case Err(_) => Err(msg + " [loc=" + locStr(j) + "]")
        }

    // ── Defs and bodies ─────────────────────────────────────────────

    def defFromJson(d: Json): Result[String, Fragment] =
        match r2(strField(d, "name"), arrField(d, "fparams")) {
            case Err(e) => Err(e)
            case Ok((name, fparams)) =>
                match r2(paramSyms(fparams), fieldAs(d, "body", flattenBody)) {
                    case Err(e) => Err(e)
                    case Ok((params, (stmts, tail))) =>
                        Ok(Ast.Fragment.FunDecl(FunDecl(name, params, stmts, tail)))
                }
        }

    /// Parameter syms, dropping the synthetic `_unit$...` param of nullary defs.
    def paramSyms(fparams: Vector[Json]): Result[String, List[String]] =
        mapR(List.filterMap(x -> x),
            mapM(fp -> match r2(strField(fp, "sym"), strField(fp, "name")) {
                case Err(e)       => Err(e)
                case Ok((sym, name)) =>
                    if (String.startsWith({prefix = "_unit$"}, name)) Ok(None) else Ok(Some(sym))
            }, Vector.toList(fparams)))

    ///
    /// Flattens a (possibly nested) Let/LocalDef/Stm/Discard chain into
    /// a list of statements plus a tail expression.
    ///
    def flattenBody(j: Json): Result[String, (List[Statement], Expr)] =
        match kindOf(j) {
            case Err(e) => Err(e)
            case Ok("Let") =>
                match r3(fieldAs(j, "bnd", b -> strField(b, "sym")),
                         fieldAs(j, "value", exprFromJson),
                         fieldAs(j, "body", flattenBody)) {
                    case Err(e)               => Err(e)
                    case Ok((x, (v, (rest, tail)))) => Ok((LetStm(Let(x, v)) :: rest, tail))
                }
            case Ok("LocalDef") =>
                andThen(fieldAs(j, "bnd", b -> strField(b, "sym")), name ->
                andThen(arrField(j, "fparams"), fparams ->
                andThen(paramSyms(fparams), params ->
                andThen(fieldAs(j, "defBody", flattenBody), inner ->
                andThen(fieldAs(j, "body", flattenBody), outer ->
                    let (innerStmts, innerTail) = inner;
                    let (rest, tail) = outer;
                    Ok((FunDeclStm(FunDecl(name, params, innerStmts, innerTail)) :: rest, tail)))))))
            case Ok("Stm") =>
                andThen(arrField(j, "exps"), exps ->
                andThen(fieldAs(j, "exp", flattenBody), restTail ->
                    let (rest, tail) = restTail;
                    mapR(ss -> (ss ++ rest, tail), stmLets(Vector.toList(exps)))))
            case Ok("Discard") =>
                match fieldAs(j, "exp", flattenBody) {
                    case Err(e)    => Err(e)
                    case Ok((ss, t)) => Ok((ss ++ (LetStm(Let("_stmt", t)) :: Nil), Unit))
                }
            case Ok(_) =>
                mapR(t -> (Nil, t), exprFromJson(j))
        }

    /// Turns each expr of a `Stm` sequence into `let _stmt = e`.
    def stmLets(exps: List[Json]): Result[String, List[Statement]] =
        mapR(lss -> List.foldLeft((acc, ss) -> acc ++ ss, Nil, lss),
            mapM(e -> mapR(st -> let (ss, t) = st; ss ++ (LetStm(Let("_stmt", t)) :: Nil), flattenBody(e)), exps))

    // ── Expressions ─────────────────────────────────────────────────

    def exprFromJson(j: Json): Result[String, Expr] =
        match kindOf(j) {
            case Err(e) => Err(e)
            case Ok(k) => match k {
                case "Cst"           => cstFromJson(j)
                case "Var"           => mapR(s -> Var(s), strField(j, "sym"))
                case "Lambda"        =>
                    // `let f = foo;` is eta-expanded by the compiler into
                    // `arg0 -> ... -> foo(arg0, ...)`; collapse it back to `Var("foo")`.
                    match unEtaExpand(j) {
                        case Some(e) => Ok(e)
                        case None    => lambdaFromJson(j)
                    }
                case "ApplyClo"      => applyCloFromJson(j)
                case "ApplyDef"      => applySymFromJson(j)
                case "ApplyLocalDef" => applySymFromJson(j)
                case "ApplySig"      => applySigFromJson(j)
                case "ApplyOp"       => errAt(j, "unsupported: effect operation call")
                case "Unary"         => unaryFromJson(j)
                case "Binary"        => binaryFromJson(j)
                case "IfThenElse"    => ifFromJson(j)
                case "Ascribe"      => fieldAs(j, "exp", exprFromJson)
                case _               => errAt(j, "unsupported expression kind")
            }
        }

    /// Constants: the DSL case is chosen by the `type` field; `value` is the
    /// pretty-printed constant (Int32 carries an `i32` suffix, Unit is `()`).
    def cstFromJson(j: Json): Result[String, Expr] =
        match r2(strField(j, "type"), strField(j, "value")) {
            case Err(e) => Err(e)
            case Ok((tpe, value)) =>
                if (tpe == "Int32") {
                    match Int32.fromString(String.dropRight(3, value)) {
                        case Some(n) => Ok(Int(n))
                        case None    => errAt(j, "bad Int32 constant '" + value + "'")
                    }
                } else if (tpe == "Bool") {
                    if (value == "true") Ok(Bool(true))
                    else if (value == "false") Ok(Bool(false))
                    else errAt(j, "bad Bool constant '" + value + "'")
                } else if (tpe == "Unit") {
                    Ok(Unit)
                } else {
                    errAt(j, "unsupported constant type '" + tpe + "'")
                }
        }

    ///
    /// `Lambda` nodes are curried (one fparam each); flatten nested lambdas into
    /// one n-ary `FunDecl`. The label is minted from the outermost Lambda node's
    /// source location: `lam$<line>$<col>` (locs are unique per source position).
    ///
    def lambdaFromJson(j: Json): Result[String, Expr] =
        match r2(lamIdFromLoc(j), collectLambda(j, Nil)) {
            case Err(e) => Err(e)
            case Ok((label, (params, bodyJ))) =>
                match flattenBody(bodyJ) {
                    case Err(e) => Err(e)
                    case Ok((stmts, tail)) => Ok(Lambda(FunDecl(label, params, stmts, tail)))
                }
        }

    /// Mints a lambda label `lam$<line>$<col>` from the node's `loc.start` coordinates.
    def lamIdFromLoc(j: Json): Result[String, String] =
        match fieldAs(j, "loc", l -> arrField(l, "start")) {
            case Err(e) => Err(e)
            case Ok(v) =>
                match Vector.toList(v) {
                    case JNumber(line) :: JNumber(col) :: Nil =>
                        match (BigDecimal.tryToInt32(line), BigDecimal.tryToInt32(col)) {
                            case (Some(l), Some(c)) =>
                                Ok("lam$" + Int32.toString(l) + "$" + Int32.toString(c))
                            case _ => errAt(j, "lambda loc coordinates are not integers")
                        }
                    case _ => errAt(j, "lambda loc.start is not a [line, col] pair")
                }
        }

    def collectLambda(j: Json, acc: List[String]): Result[String, (List[String], Json)] =
        match kindOf(j) {
            case Err(e)    => Err(e)
            case Ok("Lambda") =>
                match r2(fieldAs(j, "fparam", fp -> strField(fp, "sym")), field(j, "body")) {
                    case Err(e)     => Err(e)
                    case Ok((p, b)) => collectLambda(b, p :: acc)
                }
            case Ok(_)     => Ok((List.reverse(acc), j))
        }

    ///
    /// Detects the compiler's synthetic eta-expansion of a bare function reference.
    ///
    /// `let f = foo;` does not stay a plain `Var` in the dump: the compiler rewrites it to
    /// `arg0 -> ... -> argN -> foo(arg0, ..., argN)` where the generated fparams and the
    /// call carry `"synthetic": true` on their locs (a user-written `x -> foo(x)` does not,
    /// even though its Lambda loc is also marked synthetic). If `j` is such an expansion,
    /// returns `Some(Var(target))`, so the let keeps its original `let f = foo;` shape
    /// instead of becoming `let f = (arg0 -> ... -> foo(arg0, ...));`.
    ///
    def unEtaExpand(j: Json): Option[Expr] =
        match collectEtaParams(j, Nil) {
            case None              => None
            case Some((params, b)) =>
                match kindOf(b) {
                    case Ok("ApplyDef")      => etaExpandTarget(b, params)
                    case Ok("ApplyLocalDef") => etaExpandTarget(b, params)
                    case _                    => None
                }
        }

    ///
    /// Walks a (possibly nested) Lambda chain collecting the fparam syms, outermost first,
    /// and returns the terminal node. Requires every fparam loc to be synthetic, so that
    /// user-written lambdas bail out with `None`.
    ///
    def collectEtaParams(j: Json, acc: List[String]): Option[(List[String], Json)] =
        match kindOf(j) {
            case Err(_)       => None
            case Ok("Lambda") =>
                match fieldAs(j, "fparam", fp -> r2(strField(fp, "sym"), field(fp, "loc"))) {
                    case Err(_)         => None
                    case Ok((sym, loc)) =>
                        if (not locIsSynthetic(loc)) None
                        else match field(j, "body") {
                            case Err(_) => None
                            case Ok(b)  => collectEtaParams(b, sym :: acc)
                        }
                }
            case Ok(_)       => Some((List.reverse(acc), j))
        }

    ///
    /// If `b` is a synthetic `ApplyDef`/`ApplyLocalDef` whose args are exactly the lambda
    /// params as `Var`s, in order, returns `Some(Var(target))`; otherwise `None`
    /// (this also rejects partial applications like `add(1)`, whose args are not all Vars).
    ///
    def etaExpandTarget(b: Json, params: List[String]): Option[Expr] =
        match field(b, "loc") {
            case Err(_)  => None
            case Ok(loc) =>
                if (not locIsSynthetic(loc)) None
                else match r2(strField(b, "target"), arrField(b, "args")) {
                    case Err(_)             => None
                    case Ok((target, args)) =>
                        match allVarSyms(Vector.toList(args)) {
                            case Some(syms) if syms == params => Some(Var(target))
                            case _                             => None
                        }
                }
        }

    /// Maps each arg to its `Var` sym; `None` if any arg is not a `Var`.
    def allVarSyms(js: List[Json]): Option[List[String]] =
        match js {
            case Nil     => Some(Nil)
            case j :: rest =>
                match r2(kindOf(j), strField(j, "sym")) {
                    case Ok(("Var", s)) =>
                        match allVarSyms(rest) {
                            case None     => None
                            case Some(ss) => Some(s :: ss)
                        }
                    case _ => None
                }
        }

    /// True if `loc` is a JSON object carrying `"synthetic": true`.
    def locIsSynthetic(loc: Json): Bool =
        match loc {
            case JObject(m) =>
                match Map.get("synthetic", m) {
                    case Some(JBool(true)) => true
                    case _                 => false
                }
            case _ => false
        }

    /// `ApplyClo` nodes are curried (one arg each); flatten into Call(f, args).
    def applyCloFromJson(j: Json): Result[String, Expr] =
        match collectApplyClo(j, Nil) {
            case Err(e) => Err(e)
            case Ok((f, argJs)) =>
                match r2(exprFromJson(f), mapM(exprFromJson, argJs)) {
                    case Err(e)      => Err(e)
                    case Ok((fe, args)) => Ok(Call(fe, args))
                }
        }

    def collectApplyClo(j: Json, acc: List[Json]): Result[String, (Json, List[Json])] =
        match kindOf(j) {
            case Err(e)         => Err(e)
            case Ok("ApplyClo") =>
                match r2(field(j, "arg"), field(j, "fun")) {
                    case Err(e)     => Err(e)
                    case Ok((a, f)) => collectApplyClo(f, a :: acc)
                }
            case Ok(_)          => Ok((j, List.reverse(acc)))
        }

    /// ApplyDef / ApplyLocalDef: call of a named function by symbol.
    def applySymFromJson(j: Json): Result[String, Expr] =
        match r2(strField(j, "target"), arrField(j, "args")) {
            case Err(e) => Err(e)
            case Ok((target, args)) =>
                match mapM(exprFromJson, Vector.toList(args)) {
                    case Err(e)   => Err(e)
                    case Ok(argsE) => Ok(Call(Var(target), argsE))
                }
        }

    /// ApplySig: operator application via trait sig, e.g. target "Add.add" with 2 args.
    def applySigFromJson(j: Json): Result[String, Expr] =
        match r2(strField(j, "target"), arrField(j, "args")) {
            case Err(e) => Err(e)
            case Ok((target, args)) =>
                let n = Vector.length(args);
                if (n == 2) {
                    match binOpFromSig(target) {
                        case None    => errAt(j, "unsupported operator '" + target + "'")
                        case Some(op) =>
                            match mapM(exprFromJson, Vector.toList(args)) {
                                case Err(e)         => Err(e)
                                case Ok(a1 :: a2 :: Nil) => Ok(Binary(a1, op, a2))
                                case Ok(_)          => errAt(j, "operator '" + target + "' with wrong args")
                            }
                    }
                } else if (n == 1) {
                    match unOpFromSig(target) {
                        case None    => errAt(j, "unsupported unary operator '" + target + "'")
                        case Some(op) =>
                            match mapM(exprFromJson, Vector.toList(args)) {
                                case Err(e)      => Err(e)
                                case Ok(a :: Nil) => Ok(Unary(op, a))
                                case Ok(_)       => errAt(j, "operator '" + target + "' with wrong args")
                            }
                    }
                } else {
                    errAt(j, "unsupported operator arity for '" + target + "'")
                }
        }

    /// Bool ops arrive as Unary/Binary with SemanticOp names, e.g. "BoolOp.And".
    def unaryFromJson(j: Json): Result[String, Expr] =
        match r2(strField(j, "op"), fieldAs(j, "exp", exprFromJson)) {
            case Err(e) => Err(e)
            case Ok((op, e)) =>
                match op {
                    case "BoolOp.Not"  => Ok(Unary(UnOp.Not, e))
                    case "Int32Op.Neg" => Ok(Unary(UnOp.Neg, e))
                    case _              => errAt(j, "unsupported unary operator '" + op + "'")
                }
        }

    def binaryFromJson(j: Json): Result[String, Expr] =
        match r3(strField(j, "op"), fieldAs(j, "exp1", exprFromJson), fieldAs(j, "exp2", exprFromJson)) {
            case Err(e) => Err(e)
            case Ok((op, (e1, e2))) =>
                match binOpFromString(op) {
                    case Err(e)  => errAt(j, e)
                    case Ok(bop) => Ok(Binary(e1, bop, e2))
                }
        }

    def ifFromJson(j: Json): Result[String, Expr] =
        match r3(fieldAs(j, "cond", exprFromJson), fieldAs(j, "then", exprFromJson), fieldAs(j, "else", exprFromJson)) {
            case Err(e) => Err(e)
            case Ok((c, (t, e))) => Ok(IfThenElse(c, t, e))
        }

    // ── Operators ───────────────────────────────────────────────────

    /// Operator from an ApplySig target, e.g. "Add.add", "Order.lessEqual".
    def binOpFromSig(target: String): Option[BinOp] =
        match target {
            case "Add.add"              => Some(BinOp.Add)
            case "Sub.sub"              => Some(BinOp.Sub)
            case "Mul.mul"              => Some(BinOp.Mul)
            case "Div.div"              => Some(BinOp.Div)
            case "Order.less"           => Some(BinOp.Lt)
            case "Order.lessEqual"      => Some(BinOp.Le)
            case "Order.greater"        => Some(BinOp.Gt)
            case "Order.greaterEqual"   => Some(BinOp.Ge)
            case "Eq.eq"                => Some(BinOp.Eq)
            case "Eq.neq"               => Some(BinOp.Neq)
            case _                      => None
        }

    def unOpFromSig(target: String): Option[UnOp] =
        match target {
            case "Neg.neg" => Some(UnOp.Neg)
            case _         => None
        }

    /// Operator from a SemanticOp class name, e.g. "Int32Op.Add", "BoolOp.And".
    def binOpFromString(op: String): Result[String, BinOp] =
        match op {
            case "Int32Op.Add"  => Ok(BinOp.Add)
            case "Int32Op.Sub"  => Ok(BinOp.Sub)
            case "Int32Op.Mul"  => Ok(BinOp.Mul)
            case "Int32Op.Div"  => Ok(BinOp.Div)
            case "Int32Op.Lt"   => Ok(BinOp.Lt)
            case "Int32Op.Le"   => Ok(BinOp.Le)
            case "Int32Op.Gt"   => Ok(BinOp.Gt)
            case "Int32Op.Ge"   => Ok(BinOp.Ge)
            case "Int32Op.Eq"   => Ok(BinOp.Eq)
            case "Int32Op.Neq"  => Ok(BinOp.Neq)
            case "BoolOp.And"   => Ok(BinOp.And)
            case "BoolOp.Or"    => Ok(BinOp.Or)
            case "BoolOp.Eq"    => Ok(BinOp.Eq)
            case "BoolOp.Neq"   => Ok(BinOp.Neq)
            case _              => Err("unsupported binary operator '" + op + "'")
        }
}
