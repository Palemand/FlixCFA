eff MyEff {
    def inc(x: Int32): Int32
}

def foo(): Int32 =
    run {
        let p = MyEff.inc(2); p //cont:7, 
    } with handler MyEff {
        //cont:7 \in k
        def inc(x, k) = let r = k; let x = x + 1; let res = r(x); res
    }