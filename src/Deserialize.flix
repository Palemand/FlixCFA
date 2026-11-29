///
/// Deserializer from the Flix compiler's `--Xdump-ast` JSON output to the DSL AST.
///
/// The dump (see ../CFAFlix/main/src/ca/uwaterloo/flix/language/dbg/AstJsonDumper.scala)
/// is the TypedAst after the Dependencies phase, one JSON file per user source file at
/// `build/asts/json/<cwd-relative source path>.json`:
///   - top level: `{"source": ..., "effects": [...], "defs": [...]}`
///     (`effects` is optional: dumps from before the dumper emitted it have none)
///   - effect: `{"name", "ops": [{"name", "fparams", ...}]}`, op names qualified (`MyEff.inc`)
///   - def:  `{"name", "fparams": [{"sym", "name", ...}], "body", ...}`
///   - expr: `{"kind", "type", "eff", "loc", ...per-case fields...}`
/// Vars/binders carry `"sym"` = `"name$id"` (unique per binding) -- used directly as
/// DSL variable names, so alpha-renaming is already done by the compiler.
/// Lambdas carry no sym; they get a unique label `lam$<line>$<col>` minted from
/// their source `loc` (unique per source position).
/// Functions and effect operations used as values (`let f = foo;`, `let f = MyEff.inc;`)
/// become `Var(<def or qualified op name>)`, undoing the compiler's eta-expansion.
///
/// The result is the *surface* AST (`Ast.SurfaceProgram`): the deserializer is
/// structure-preserving, so `Let`/`LocalDef`/`Stm`/`Discard` may appear in any
/// expression position (e.g. inside an if-branch). Flattening into statement lists
/// is done afterwards by `Anf.program`.
///
/// Continuations: a handler rule keeps its continuation `k` as its last parameter (that
/// is all the dump says about it), and every operation call gets a continuation label
/// `cont$<line>$<col>` minted from its own source position -- the same convention as the
/// lambda labels above. Both are minted here, because a source position is only known at
/// this point, and both are unique per node without a counter.
///
/// Supported subset: Cst, Var, Lambda, ApplyClo, ApplyDef, ApplyLocalDef, ApplySig
/// (operators), Unary/Binary (bool ops), IfThenElse, Ascribe, Let, LocalDef, Stm,
/// Discard, ApplyOp (effect operation call), Handler, RunWith. Handler rules keep the
/// continuation as their last parameter. Anything else (match, tags, tuples, records,
/// channels, ...) is a hard error naming the kind and source location.
///
mod Deserialize {

    import java.nio.file.Files
    import java.nio.file.Paths
    import java.io.IOException

    use Util.Json.Json
    use Util.Json.Json.{JArray, JObject, JString, JBool, JNumber}
    use Result.{Ok, Err}
    use Option.{Some, None}
    use Ast.{SurfaceProgram, SurfaceFrag, SurfaceFunDecl, SurfaceOpDecl, SurfaceOpImpl, SurfaceExpr, UnOp, BinOp, Cont}
    use Ast.SurfaceProgram.SurfaceProgram
    use Ast.SurfaceFunDecl.SurfaceFunDecl
    use Ast.SurfaceOpDecl.SurfaceOpDecl
    use Ast.SurfaceOpImpl.SurfaceOpImpl
    use Ast.Cont.Cont
    use Ast.SurfaceExpr.{Let, LocalDef, Int, Bool, Var, Unit, Lambda, Unary, Binary, Call, IfThenElse,
                         OpCall, Run, Handler}

    ///
    /// Reads and deserializes a dumped-AST JSON file.
    ///
    pub def programFromJsonFile(path: String): Result[String, SurfaceProgram] \ IO =
        try {
            let bytes = Files.readAllBytes(Paths.get(path));
            programFromJsonString(String.fromBytes(Array.toVector(bytes)))
        } catch {
            case _: IOException => Err("cannot read file: " + path)
        }

    ///
    /// Parses a JSON string and deserializes it.
    ///
    pub def programFromJsonString(s: String): Result[String, SurfaceProgram] =
        match Util.Json.parse(s) {
            case Err(_) => Err("invalid JSON")
            case Ok(j)  => programFromJson(j)
        }

    ///
    /// Deserializes an already-parsed JSON value.
    ///
    /// Fragments: effect declarations first, then defs.
    ///
    pub def programFromJson(j: Json): Result[String, SurfaceProgram] =
        andThen(optArrField(j, "effects"), effs ->
        andThen(mapM(effFromJson, effs), effFrags ->
        andThen(arrField(j, "defs"), defs ->
        andThen(mapM(defFromJson, Vector.toList(defs)), defFrags ->
            Ok(SurfaceProgram(effFrags ++ defFrags))))))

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

    /// An optional array field: a missing field is the empty list.
    def optArrField(j: Json, k: String): Result[String, List[Json]] =
        andThen(asObj(j), m ->
            match Map.get(k, m) {
                case None            => Ok(Nil)
                case Some(JArray(a)) => Ok(Vector.toList(a))
                case Some(_)         => Err("field '" + k + "' is not an array")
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

    def defFromJson(d: Json): Result[String, SurfaceFrag] =
        match r2(strField(d, "name"), arrField(d, "fparams")) {
            case Err(e) => Err(e)
            case Ok((name, fparams)) =>
                match r2(paramSyms(fparams), fieldAs(d, "body", exprFromJson)) {
                    case Err(e) => Err(e)
                    case Ok((params, body)) => Ok(Ast.SurfaceFrag.SurfaceFunDecl(SurfaceFunDecl(name, params, body)))
                }
        }

    /// `eff E { def op(ps): T ... }`; op names are qualified (`E.op`).
    def effFromJson(e: Json): Result[String, SurfaceFrag] =
        match r2(strField(e, "name"), arrField(e, "ops")) {
            case Err(err) => Err(err)
            case Ok((name, ops)) =>
                mapR(ds -> Ast.SurfaceFrag.EffDecl(name, ds), mapM(opDeclFromJson, Vector.toList(ops)))
        }

    /// An op declaration; nullary ops lose their synthetic `_unit$...` param like defs.
    def opDeclFromJson(o: Json): Result[String, SurfaceOpDecl] =
        match r2(strField(o, "name"), arrField(o, "fparams")) {
            case Err(e) => Err(e)
            case Ok((name, fparams)) => mapR(ps -> SurfaceOpDecl(name, ps), paramSyms(fparams))
        }

    /// Parameter syms, dropping the synthetic `_unit$...` param of nullary defs.
    /// The check is on `sym` (always `_unit$<id>`); the dumper writes `name` as the
    /// bare text `_unit`, so a prefix check on `name` never matched real dumps.
    def paramSyms(fparams: Vector[Json]): Result[String, List[String]] =
        mapR(List.filterMap(x -> x),
            mapM(fp -> match strField(fp, "sym") {
                case Err(e)  => Err(e)
                case Ok(sym) =>
                    if (String.startsWith({prefix = "_unit$"}, sym)) Ok(None) else Ok(Some(sym))
            }, Vector.toList(fparams)))

    // ── Expressions ─────────────────────────────────────────────────

    def exprFromJson(j: Json): Result[String, SurfaceExpr] =
        match kindOf(j) {
            case Err(e) => Err(e)
            case Ok(k) => match k {
                case "Let"           => letFromJson(j)
                case "LocalDef"      => localDefFromJson(j)
                case "Stm"           => stmFromJson(j)
                case "Discard"       => mapR(e -> Let("_stmt", e, Unit), fieldAs(j, "exp", exprFromJson))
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
                case "ApplyOp"       => applyOpFromJson(j)
                case "Handler"       => handlerFromJson(j)
                case "RunWith"       => runWithFromJson(j)
                case "Unary"         => unaryFromJson(j)
                case "Binary"        => binaryFromJson(j)
                case "IfThenElse"    => ifFromJson(j)
                case "Ascribe"      => fieldAs(j, "exp", exprFromJson)
                case _               => errAt(j, "unsupported expression kind")
            }
        }

    /// `let x = value; body`
    def letFromJson(j: Json): Result[String, SurfaceExpr] =
        match r3(fieldAs(j, "bnd", b -> strField(b, "sym")),
                 fieldAs(j, "value", exprFromJson),
                 fieldAs(j, "body", exprFromJson)) {
            case Err(e)              => Err(e)
            case Ok((x, (v, body))) => Ok(Let(x, v, body))
        }

    /// `def g(params) = defBody; body` (possibly recursive).
    def localDefFromJson(j: Json): Result[String, SurfaceExpr] =
        andThen(fieldAs(j, "bnd", b -> strField(b, "sym")), name ->
        andThen(arrField(j, "fparams"), fparams ->
        andThen(paramSyms(fparams), params ->
        andThen(fieldAs(j, "defBody", exprFromJson), defBody ->
        andThen(fieldAs(j, "body", exprFromJson), body ->
            Ok(LocalDef(name, params, defBody, body)))))))

    /// `e1; ...; en; exp` becomes `let _stmt = e1; ... let _stmt = en; exp`
    /// (ANF freshens the repeated `_stmt` binder).
    def stmFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(fieldAs(j, "exps", v -> match v {
                     case JArray(a) => mapM(exprFromJson, Vector.toList(a))
                     case _         => Err("field 'exps' is not an array")
                 }),
                 fieldAs(j, "exp", exprFromJson)) {
            case Err(e)          => Err(e)
            case Ok((es, tail)) => Ok(List.foldRight((e, acc) -> Let("_stmt", e, acc), tail, es))
        }

    /// Constants: the DSL case is chosen by the `type` field; `value` is the
    /// pretty-printed constant (Int32 carries an `i32` suffix, Unit is `()`).
    def cstFromJson(j: Json): Result[String, SurfaceExpr] =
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
    def lambdaFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(lamIdFromLoc(j), collectLambda(j, Nil)) {
            case Err(e) => Err(e)
            case Ok((label, (params, bodyJ))) =>
                mapR(body -> Lambda(SurfaceFunDecl(label, params, body)), exprFromJson(bodyJ))
        }

    /// Mints a lambda label `lam$<line>$<col>` from the node's `loc.start` coordinates.
    def lamIdFromLoc(j: Json): Result[String, String] =
        match locStart(j) {
            case Err(e)     => Err(e)
            case Ok((l, c)) => Ok("lam$" + Int32.toString(l) + "$" + Int32.toString(c))
        }

    /// Mints the continuation label of a do-site, `cont$<line>$<col>`, from the
    /// `ApplyOp` node's `loc.start` -- the same convention as `lamIdFromLoc`.
    def contIdFromLoc(j: Json): Result[String, Cont] =
        match locStart(j) {
            case Err(e)     => Err(e)
            case Ok((l, c)) => Ok(Cont("cont$" + Int32.toString(l) + "$" + Int32.toString(c)))
        }

    ///
    /// The node's `loc.start` as `(line, col)`.
    ///
    /// Source positions are what the label minting above is keyed on (`lam$<line>$<col>`
    /// for lambdas, `cont$<line>$<col>` for the continuation of a do-site). A position is
    /// unique per node, so the labels are unique without a counter.
    ///
    def locStart(j: Json): Result[String, (Int32, Int32)] =
        match fieldAs(j, "loc", l -> arrField(l, "start")) {
            case Err(e) => Err(e)
            case Ok(v) =>
                match Vector.toList(v) {
                    case JNumber(line) :: JNumber(col) :: Nil =>
                        match (BigDecimal.tryToInt32(line), BigDecimal.tryToInt32(col)) {
                            case (Some(l), Some(c)) => Ok((l, c))
                            case _ => errAt(j, "loc coordinates are not integers")
                        }
                    case _ => errAt(j, "loc.start is not a [line, col] pair")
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
    /// Detects the compiler's synthetic eta-expansion of a bare function or effect
    /// operation reference.
    ///
    /// `let f = foo;` does not stay a plain `Var` in the dump: the compiler rewrites it to
    /// `arg0 -> ... -> argN -> foo(arg0, ..., argN)` where the generated fparams and the
    /// call carry `"synthetic": true` on their locs (a user-written `x -> foo(x)` does not,
    /// even though its Lambda loc is also marked synthetic). If `j` is such an expansion,
    /// returns `Some(Var(target))`, so the let keeps its original `let f = foo;` shape
    /// instead of becoming `let f = (arg0 -> ... -> foo(arg0, ...));`.
    /// Operations are handled the same way: `let f = MyEff.inc;` (dumped as
    /// `arg0 -> MyEff.inc(arg0)` with an `ApplyOp` body) becomes `Var("MyEff.inc")`.
    ///
    def unEtaExpand(j: Json): Option[SurfaceExpr] =
        match collectEtaParams(j, Nil) {
            case None              => None
            case Some((params, b)) =>
                match kindOf(b) {
                    case Ok("ApplyDef")      => etaExpandTarget(b, params)
                    case Ok("ApplyLocalDef") => etaExpandTarget(b, params)
                    case Ok("ApplyOp")       => etaExpandTarget(b, params)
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
    /// If `b` is a synthetic `ApplyDef`/`ApplyLocalDef`/`ApplyOp` whose args are exactly the lambda
    /// params as `Var`s, in order, returns `Some(Var(target))`; otherwise `None`
    /// (this also rejects partial applications like `add(1)`, whose args are not all Vars).
    ///
    def etaExpandTarget(b: Json, params: List[String]): Option[SurfaceExpr] =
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

    /// `E.op(args)`: effect operation call; target is the qualified op name, plus the
    /// label of the do-site's continuation (`cont$<line>$<col>`, from the node's position).
    def applyOpFromJson(j: Json): Result[String, SurfaceExpr] =
        match r3(strField(j, "target"), contIdFromLoc(j), arrField(j, "args")) {
            case Err(e) => Err(e)
            case Ok((target, (cont, args))) =>
                mapR(argsE -> OpCall(target, cont, argsE), mapM(exprFromJson, Vector.toList(args)))
        }

    /// `handler E { def op(ps, k) = body ... }`; the continuation `k` stays the last param.
    def handlerFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(strField(j, "effect"), arrField(j, "rules")) {
            case Err(e) => Err(e)
            case Ok((effName, rules)) => mapR(implsE -> Handler(effName, implsE), mapM(opImplFromJson, Vector.toList(rules)))
        }

    def opImplFromJson(r: Json): Result[String, SurfaceOpImpl] =
        match r3(strField(r, "op"), fieldAs(r, "fparams", v -> match v {
                     case JArray(a) => paramSyms(a)
                     case _         => Err("field 'fparams' is not an array")
                 }), fieldAs(r, "body", exprFromJson)) {
            case Err(e)                   => Err(e)
            case Ok((op, (params, body))) => Ok(SurfaceOpImpl(op, params, body))
        }

    /// `run { body } with handler`; `body` is the block itself, not a lambda.
    def runWithFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(fieldAs(j, "body", exprFromJson), fieldAs(j, "handler", exprFromJson)) {
            case Err(e)      => Err(e)
            case Ok((b, h)) => Ok(Run(b, h))
        }

    /// `ApplyClo` nodes are curried (one arg each); flatten into Call(f, args).
    def applyCloFromJson(j: Json): Result[String, SurfaceExpr] =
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
    def applySymFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(strField(j, "target"), arrField(j, "args")) {
            case Err(e) => Err(e)
            case Ok((target, args)) =>
                match mapM(exprFromJson, Vector.toList(args)) {
                    case Err(e)   => Err(e)
                    case Ok(argsE) => Ok(Call(Var(target), argsE))
                }
        }

    /// ApplySig: operator application via trait sig, e.g. target "Add.add" with 2 args.
    def applySigFromJson(j: Json): Result[String, SurfaceExpr] =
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
    def unaryFromJson(j: Json): Result[String, SurfaceExpr] =
        match r2(strField(j, "op"), fieldAs(j, "exp", exprFromJson)) {
            case Err(e) => Err(e)
            case Ok((op, e)) =>
                match op {
                    case "BoolOp.Not"  => Ok(Unary(UnOp.Not, e))
                    case "Int32Op.Neg" => Ok(Unary(UnOp.Neg, e))
                    case _              => errAt(j, "unsupported unary operator '" + op + "'")
                }
        }

    def binaryFromJson(j: Json): Result[String, SurfaceExpr] =
        match r3(strField(j, "op"), fieldAs(j, "exp1", exprFromJson), fieldAs(j, "exp2", exprFromJson)) {
            case Err(e) => Err(e)
            case Ok((op, (e1, e2))) =>
                match binOpFromString(op) {
                    case Err(e)  => errAt(j, e)
                    case Ok(bop) => Ok(Binary(e1, bop, e2))
                }
        }

    def ifFromJson(j: Json): Result[String, SurfaceExpr] =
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
