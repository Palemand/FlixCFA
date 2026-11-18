// The main entry point.
def main(): Unit =
    ()

def bar(): Unit \ IO=
    let x = 5;
    let f = _ -> x;
    println(f());
    ()


def baz(): Int32 =
    let x = 2;
    def biz (): Unit = {()};
    let _ = biz();
    let baz = 9;
    x + baz