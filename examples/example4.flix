// tests that lets are correctly hoisted up from ifs
def bar(): Int32 = 
    baz()(2)

def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def baz(): Int32 -> Int32 =
    let x = if (true) {
        let y = inc;
        y
    } else {
        let y = dec;
        y
    };
    x