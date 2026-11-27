// multiple calls to function from different places
def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def foo(f: Int32 -> Int32): Int32 = 
    f(10)

def bar(): Int32 = 
    let x = foo(inc);
    let y = foo(dec);
    x + y