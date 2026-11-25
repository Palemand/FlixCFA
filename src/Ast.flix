mod Ast {
    pub enum Program (List[Fragment]) with Eq, Order, ToString

    pub enum Fragment with Eq, Order, ToString {
        case FunDecl (FunDecl)
        //no effects yet!
    }

    /// A function with a unique label: top-level defs and local defs use their
    /// (unique) binder name, lambdas use a loc-derived label `lam$<line>$<col>`.
    pub enum FunDecl (String, List[String], List[Statement], Expr) with Eq, Order, ToString

    pub enum Statement with Eq, Order, ToString {
        case LetStm (Let)
        case FunDeclStm (FunDecl)
    }

    pub enum Let (String, Expr) with Eq, Order, ToString

    pub enum Expr with Eq, Order, ToString {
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
