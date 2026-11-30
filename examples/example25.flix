eff MyEff {
    def ask(): Int32 -> Int32
} 

def inc(x: Int32): Int32 = let incres = x + 1; incres 
def dec(x: Int32): Int32 = let incres = x - 1; incres 

def foo(): Int32 -> Int32 =
    let biglamda = _ -> {
        let g = MyEff.ask();
        let smollambda = x -> {let tempg = g(x); tempg + 1};
        smollambda
    };

    let h = handler MyEff {
        def ask(k) = 
            let f1 = k(inc);
            let f2 = k(dec);
            let r = x -> f1(x) + f2(x);
            r
    };
    let hres = h(biglamda);
    hres
