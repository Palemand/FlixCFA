// The main entry point.
def foo(): Unit =
    ???

def bar(): Unit \ IO=
    let x = 5;
    let f = _ -> x;
    println(f());
    ()
