// testing that unit is treated like a value, and that local defs have a different scope than global defintions.
def main(): Unit \ {} = 
    def foo(): Unit =
        ();
    foo()

def foo(): Unit = 
    ()