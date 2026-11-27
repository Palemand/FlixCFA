// tests that effects point to all handlers

eff MyEff {
    def inc(x: Int32): Int32
}

def h1(f: Unit -> b \ ef): b \ ef - MyEff =
    run {
        f()
    } with handler MyEff {
        def inc(x, k) = k(x + 1)
    }

def h2(f: Unit -> b \ ef): b \ ef - MyEff =
    run {
        f()
    } with handler MyEff {
        def inc(x, k) = k(2)
    }