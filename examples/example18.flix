eff MyEff {
    def inc(x: Int32): Int32
}

def foo(): Int32 =
    handler MyEff {
        def inc(x, k) = k(x + 1)
    } (_ -> MyEff.inc(2))

def bar(): Int32 \ MyEff =
    let _x = MyEff.inc;
    8

def h2(f: Unit -> b \ ef): b \ ef - MyEff =
    run {
        f()
    } with handler MyEff {
        def inc(_x, k) = k(2)
    }