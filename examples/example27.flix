// tests that resuming a continuation captured in a callee returns the value of the
// whole handled computation (r = give), not only the callee's tail
eff E {
    def ask(): Unit
}

def give(): Int32 = 1

def get(): Unit \ E = E.ask()

def foo(): Unit -> Int32 =
    run {
        get();
        give
    } with handler E {
        def ask(k) = {
            let r = k();
            r
        }
    }
