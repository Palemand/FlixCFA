// tests that arguments are not mixed
def foo(f: Int32 -> Int32, g: Int32 -> Int32): Int32 =
    f(1) + g(2)

def inc(x: Int32): Int32 =
    x + 1

def dec(x: Int32): Int32 =
    x - 1

def baz(): Int32 = 
    foo(inc, dec)