// tests nested ifs
def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def sq(x: Int32): Int32 = 
    x * x

def foo(): Int32 = 
    let f = if (true) {
        if (true) {
            inc 
        } else {
            dec
        }
    } else {
        sq
    };
    f(42)

eff MyEff {
    def inc(x: Int32): Int32
}
