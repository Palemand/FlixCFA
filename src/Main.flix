// The main entry point.
def foo(): Unit =
    ()

def bar(): Unit \ IO=
    let x = 5;
    let f = _ -> x;
    println(f());
    ()


def baz(): Int32 =
    let _x = 5;
    let y = (let s = 10; s);
    y