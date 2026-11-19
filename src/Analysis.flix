def solver(): Unit \ IO =
    let something = #{
        
        PosFun(x, x) :- FunDecl(x). 
        PosFun(y, x) :- Let(x, e), PosFun(y, e).


        //facts
        FunDecl("foo").
        Let("x", "10").
        Let("y", "3").

        FunDecl("bar").
        Let("f", "foo").
    };
    let x = query something select (x,y) from PosFun(x,y);
    println(x)