eff MyEff {
    def inc(x: Int32): Int32
}

def runInc(f: Unit -> Int32 \ ef): Int32 \ ef - MyEff = 
    run {
        f()
    } with handler MyEff {
        def inc(x, k) = k(x + 1)
    }

def foo(): Int32 =
    runInc(_ -> MyEff.inc(10))