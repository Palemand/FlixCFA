mod TAst {
    pub enum Program (List[Fragment])

    pub enum Fragment {
        case EffDecl
        case FunDecl 
    }

    pub enum FunDecl (String, String) //types and shit

    pub enum Expr2 {
        case J
        case FDeclExpr (FunDecl)
    }
}
