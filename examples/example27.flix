eff MyEff {
    def ask(): Int32 -> Int32
}

def inc(x: Int32): Int32 = let incres = 1 + x; incres

def foo(): (Int32 -> Int32) \ MyEff =
    let f = MyEff.ask();
    let g = f;
    g

def hfoo(): (Int32 -> Int32) =
    let h = handler MyEff {
        def ask(k) = k(inc)
    };
    let lambdatobehandled = _ -> {
        let x = foo();
        let g = arg -> x(arg);
        g
    };
    let hres = h(lambdatobehandled);
    hres

