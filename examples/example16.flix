// tests that effects can be assigned to vars

eff MyEff {
    def inc(x: Int32): Int32
}

def foo(): Int32 = 
    let _f = MyEff.inc;
    2