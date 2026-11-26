// tests alias chains
def foo(): Int32 = 
    let a = inc;
    let b = a;
    let c = b;
    let d = c;
    let e = d;
    e(10)

def inc(x: Int32): Int32 =
    x + 1