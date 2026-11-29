mod Ast {
    use Ast.OpImpl
    use Ast.SurfaceExpr
    use Ast.SurfaceFrag
    // ── Surface layer: output of Deserialize, input of Anf ──────────

    pub enum SurfaceProgram (List[SurfaceFrag]) with Eq, Order, ToString

    pub enum SurfaceFrag with Eq, Order, ToString {
        case EffDecl(String, List[SurfaceOpDecl])
        case SurfaceFunDecl (SurfaceFunDecl)
    }

    pub enum SurfaceFunDecl(String, List[String], SurfaceExpr) with Eq, Order, ToString

    pub enum SurfaceOpDecl(String, List[String]) with Eq, Order, ToString

    pub enum SurfaceCont(String, String) with Eq, Order, ToString //string(string), where first string is what we name continuation and second is the "name" of its param

    pub enum SurfaceOpImpl(String, SurfaceCont, List[String], SurfaceExpr) with Eq, Order, ToString

    /// A surface function: name/label, params, body. Top-level defs use their
    /// name, lambdas a loc-derived label `lam$<line>$<col>`.

    pub enum SurfaceExpr with Eq, Order, ToString {
        // Effects
        case OpCall(String, List[SurfaceExpr])
        case Run(SurfaceExpr, SurfaceExpr) // run { expr } with expr
        case Handler(String, List[SurfaceOpImpl])

        // binding forms
        case Let (String, SurfaceExpr, SurfaceExpr)                    // let x = e1; e2
        case LocalDef (String, List[String], SurfaceExpr, SurfaceExpr) // def g(ps) = e1; e2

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

    // ── Flat layer (post-ANF): output of Anf, input of Analysis ─────

    pub enum Program (List[Fragment]) with Eq, Order, ToString

    pub enum Fragment with Eq, Order, ToString {
        case FunDecl (FunDecl)
        case EffDecl (EffDecl)
    }

    pub enum EffDecl (String, List[OpDecl]) with Eq, Order, ToString

    pub enum OpDecl (String, List[String]) with Eq, Order, ToString

    /// A function with a unique label: top-level defs and local defs use their
    /// (unique) binder name, lambdas use a loc-derived label `lam$<line>$<col>`.
    pub enum FunDecl (String, List[String], List[Statement], Expr) with Eq, Order, ToString

    pub enum Statement with Eq, Order, ToString {
        case LetStm (Let)
        case FunDeclStm (FunDecl)
    }

    pub enum Let (String, Expr) with Eq, Order, ToString

    pub enum Cont(String, String) with Eq, Order, ToString //string(string), where first string is what we name continuation and second is the "name" of its param

    pub enum OpImpl(String, Cont, List[String], List[Statement], Expr) with Eq, Order, ToString

    pub enum Expr with Eq, Order, ToString {
        // Effects
        case Handler (String, String, List[OpImpl])
        case OpCall(String, List[Expr])

        //values
        case Int (Int32)
        case Bool (Bool)
        case Var (String)
        case Unit
        case Lambda (FunDecl)

        //compounds
        case Unary (UnOp, Expr)
        case Binary (Expr, BinOp, Expr)
        case Call (Expr, List[Expr])
        case IfThenElse (Expr, Expr, Expr)
    }

    pub def exprToString(exp: Expr): String = 
        match exp {
            case Expr.Var(s) => s
            case Expr.Lambda(FunDecl.FunDecl(label, _, _, _)) => label
            case e => "${e}"
        }


    pub enum UnOp with Eq, Order, ToString {
        case Not, Neg
    }
    pub enum BinOp with Eq, Order, ToString {
        case Add, Sub, Mul, Div
        case Le, Lt, Ge, Gt, Eq, Neq
        case And, Or
    }
}
