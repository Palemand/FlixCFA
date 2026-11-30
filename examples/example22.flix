// A function-valued operation argument: the only way value flow becomes visible in the
// current analysis, since constants (Int(2), x + 1) are never value sources.
//
// eff MyEff { def inv(f: Unit -> Int32): Unit -> Int32 }
// def give(_u: Unit): Int32 = 1
// def foo(): Unit -> Int32 =
//     run { MyEff.inv(give) } with handler MyEff { def inv(f, k) = k(f) }

eff MyEff {
    def inv(f: Unit -> Int32): Unit -> Int32
}

def give(_u: Unit): Int32 = 1

def foo(): Unit -> Int32 =
    run {
        MyEff.inv(give)
    } with handler MyEff {
        def inv(f, k) = k(f)
    }
