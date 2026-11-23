def bar(x: Int32): Int32 = 
    x

def foo(): Int32 = 
    let f = (x) -> bar(x) + 3;
    f(2)