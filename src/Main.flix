use Sys.Exit

// The main entry point.
def main(): Unit \ IO + Abort =
    testing(9)


def run_json(): Unit \ IO + Abort + Sys.Env =
    let args = Sys.Env.getArgs();
    let arg0 = List.head(args) |> Option.getOrAbort;
    let prog = Deserialize.programFromJsonFile(arg0);
    let anf = match prog {
        case Ok(p) => Anf.program(p)
        case Err(_t) => Abort.abort(RichString.text("?"))
    };
    println(solver(anf))
 



///
/// Runs the 0-CFA on `examples/example<n>.flix`, e.g. `testing(4)` from the REPL
/// (`java -jar flixWithDump.jar repl`, started in the project root).
///
def testing(n: Int32): Unit \ IO + Abort =
    let prg2 = loadExample(n);
    //printFacts(collectFactsProgram(prg2));
    //println("____");
    println(solver(prg2))

///
/// Runs HMCFA, H(h, m), on `examples/example<n>.flix`, e.g. `testingH(23, 1, 1)`:
/// prints the context-sensitive store, the call-site -> callee relation, unhandled
/// operations and the projection to 0-CFA-style `(value, var)` pairs.
///
def testingH(n: Int32, m: Int32, h: Int32): Unit \ IO + Abort =
    let prg = loadExample(n);
    let r = Hmcfa.analyze(m, h, prg);
    println("-- store (H(${h}, ${m})) --");
    println(String.trimRight(Hmcfa.showStore(r)));
    println("-- callees --");
    Set.forEach(match (site, callee) -> println("${site} -> ${callee}"), r#callees);
    println("-- unhandled: ${r#unhandled}");
    println("-- projection --");
    println(Hmcfa.projectResult(r))

///
/// Regenerates the JSON dump of `examples/example<n>.flix` with `dump_ast.sh`,
/// deserializes it and normalizes it to ANF. The old dump is deleted first, so a
/// failed dump is never analyzed stale. A non-zero exit of the dump is only a
/// warning: the dumper writes the JSON before later compiler phases (e.g.
/// redundancy checks) may fail.
///
def loadExample(n: Int32): Ast.Program \ IO + Abort =
    let src  = "examples/example${n}.flix";
    let json = "build/asts/json/examples/example${n}.flix.json";
    if (not exampleExists(src)) Abort.abort(RichString.text("no such example: " + src)) else ();
    removeStaleDump(json);
    match runDumpAst(src) {
        case Ok(0)    => ()
        case Ok(code) => println("warning: dump_ast.sh exited with ${code}")
        case Err(e)   => Abort.abort(RichString.text("cannot run dump_ast.sh: ${e}"))
    };
    match Deserialize.programFromJsonFile(json) {
        case Ok(p)  => Anf.program(p)
        case Err(e) => Abort.abort(RichString.text(e))
    }

/// True if `path` exists (false on I/O error).
def exampleExists(path: String): Bool \ IO =
    match Fs.FileTest.runWithIO(() -> Fs.FileTest.exists(path)) {
        case Ok(b)  => b
        case Err(_) => false
    }

/// Deletes `path` if present; a missing file is fine.
def removeStaleDump(path: String): Unit \ IO =
    discard Fs.FileWrite.runWithIO(() -> Fs.FileWrite.delete(path))

///
/// Runs `sh dump_ast.sh <src>` (the script has no shebang) with stderr merged into
/// stdout, prints its output, and returns its exit code. The output is drained before
/// waiting, so a long compiler report cannot fill the pipe and block the child.
///
def runDumpAst(src: String): Result[IoError, Int32] \ IO =
    Sys.Process.runWithIO(() ->
        match Sys.Process.exec("sh", "-c" :: "sh dump_ast.sh ${src} 2>&1" :: Nil) {
            case Err(e) => Err(e)
            case Ok(ph) =>
                match Sys.Process.stdout(ph) {
                    case Err(e)  => Err(e)
                    case Ok(out) =>
                        match readAll(out) {
                            case Err(e)    => Err(e)
                            case Ok(bytes) =>
                                let text = String.trimRight(String.fromBytes(bytes));
                                if (String.isEmpty(text)) () else println(text);
                                Sys.Process.waitFor(ph)
                        }
                }
        })

/// Reads `out` until end of stream.
def readAll(out: Sys.StdOut.StdOut): Result[IoError, Vector[Int8]] \ IO =
    region rc {
        let buf = Array.repeat(rc, 4096, 0i8);
        readChunks(buf, out, Vector.empty())
    }

def readChunks(buf: Array[Int8, r], out: Sys.StdOut.StdOut, acc: Vector[Int8]): Result[IoError, Vector[Int8]] \ r + IO =
    match Readable.read(buf, out) {
        case Err(e) => Err(e)
        case Ok(0)  => Ok(acc)
        case Ok(k)  => readChunks(buf, out, Vector.append(acc, Vector.take(k, Array.toVector(buf))))
    }
