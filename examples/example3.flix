// tests that a function-parameter can have two function assigned,
// and both of these functions are then found in the analysis.
def bar(f: Int32 -> Int32): Int32 = 
    f(2)

def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def baz(): Int32 =
    let x = if (true) {
        bar(inc)
    } else {
        bar(dec)
    };
    x