eff E {
    def ask(): Unit
}

def give(): Int32 = 1

def get(): Unit \ E = E.ask()      // the operation is performed inside a called function

def foo(): Unit -> Int32 =
    run {
        get();
        give                         // the handled computation returns `give`
    } with handler E {
        def ask(k) = {
            let r = k();             // resuming runs `get` to the end, then the rest of the run body
            r                        // so r = give
        }
    }