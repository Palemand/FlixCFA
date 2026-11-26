use Sys.Exit

// The main entry point.
def main(): Unit \ IO + Abort =
    testing()


def run_json(): Unit \ IO + Abort + Sys.Env =
    let args = Sys.Env.getArgs();
    let arg0 = List.head(args) |> Option.getOrAbort;
    let prog = Deserialize.programFromJsonFile(arg0);
    let anf = match prog {
        case Ok(p) => Anf.program(p)
        case Err(_t) => Abort.abort(RichString.text("?"))
    };
    println(solver(anf))
 



def testing(): Unit \ IO + Abort =
    let prg = Deserialize.programFromJsonFile("build/asts/json/examples/example9.flix.json");
    let prg2 = match prg {
        case Ok(p) => Anf.program(p)
        case Err(_t) => Abort.abort(RichString.text("?"))
    };
    printFacts(collectFactsProgram(prg2));
    println("____");
    println(solver(prg2))