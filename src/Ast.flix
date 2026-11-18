mod Ast {
    pub enum Program (List[Fragment])

    pub enum Fragment {
        case FunDecl 
    }

    pub enum FunDecl (String, List[Let], Expr)

    pub enum Let (String, Expr)

    pub enum Expr {
        case Int (Int32)
        case Bool (Bool)
        case Val (String)
        case Unary (UnOp, Expr)
        case Binary (Expr, BinOp, Expr)
        case FDeclExpr (FunDecl)
        case Call (Expr, List[Expr])
        case LetExpr (Let, Expr)
        case IfThenElse (Expr, Expr, Expr)
    }

    pub enum UnOp {
        case Not
        case Neg
    }
    pub enum BinOp {
        case Add
        case Sub
        case Mul
        case Div
        case Le
        case Lt
        case Ge
        case Gt
        case Eq
    }
}
