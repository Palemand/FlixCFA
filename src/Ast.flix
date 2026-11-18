mod Ast {
    pub enum Program (List[Fragment])

    pub enum Fragment {
        case FunDecl 
        //no effects yet!
    }

    pub enum FunDecl (String, Fun)

    pub enum Fun (List[String], List[Statement], Expr)

    pub enum Statement {
        case LetStm (Let)
        case FunDeclStm (FunDecl)
    }

    pub enum Let (String, Expr)

    pub enum Expr {
        //values
        case Int (Int32)
        case Bool (Bool)
        case Var (String)
        case Unit
        case Lambda (Fun)
        
        //compounds
        case Unary (UnOp, Expr)
        case Binary (Expr, BinOp, Expr)
        case Call (Expr, List[Expr])
        case IfThenElse (Expr, Expr, Expr)
    }

    pub enum UnOp {
        case Not, Neg
    }
    pub enum BinOp {
        case Add, Sub, Mul, Div
        case Le, Lt, Ge, Gt, Eq, Neq
        case And, Or
    }
}
