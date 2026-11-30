eff MyEff {
    def inc(x: Int32): Int32
}

def foo(): Int32 \ MyEff =
    let x = MyEff.inc(2);
    x

def bar(): Int32 =
    run {
        let x = foo; x()
    } with handler MyEff {
        def inc(x, k) = let incrementus = x + 1; let result = k(incrementus); result
    }