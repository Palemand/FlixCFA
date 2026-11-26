// tests that recursion does not break the system
def foo(x: Int32): Int32 = 
    let g = if (x == 0) {
        ident
    } else {
        foo
    };
    g(x)

def ident(x: Int32): Int32 = 
    x