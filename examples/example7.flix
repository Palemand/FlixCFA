// tests shadowing for variables
def bar(): Int32 = 
    baz()(2)

def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def baz(): Int32 -> Int32 =
    let x = if (true) {
        let x = inc;
        x
    } else {
        let x = dec;
        x
    };
    x