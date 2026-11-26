// tests functions with different amounts of arguments
def bar(): Int32 = 
    baz()(2, 2)

def plus(x: Int32, y: Int32): Int32 =
    x + y

def minus(x: Int32, y: Int32): Int32 =
    x - y

def baz(): Int32 -> Int32 -> Int32 =
    let x = if (true) {
        plus
    } else {
        minus
    };
    x