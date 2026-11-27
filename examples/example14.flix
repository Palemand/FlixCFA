eff MyEff {
    def inc(x: Int32): Int32
    def dec(x: Int32): Int32
}

def foo(): Int32 = 
    let f = if (true) {
        MyEff.inc
    } else {
        MyEff.dec
    };
    handleMyEff(_ -> f(10))

def handleMyEff(f: Unit -> Int32 \ ef): Int32 \ ef - MyEff =
    run {
        f()
    } with handler MyEff {
        def inc(x, k) = k(x + 1)
        def dec(x, k) = k(x - 1)
    }