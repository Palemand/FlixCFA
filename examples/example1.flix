// tests that global functions can be assigned to variables
def foo(): Int32 = 
    let x = 10;
    let y = 3;
    x + y

def bar(): Unit =
    let _f = foo;
    ()