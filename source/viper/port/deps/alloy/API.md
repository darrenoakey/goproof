# deps/alloy — OPEN: not implemented

`port/server/frontends_http_viper_http_server.go` (POST `/alloy`, `generateAlloyModel`) imports `gobra-direct/viper/deps/alloy`.
There is no Go code here: the original calls the Alloy Analyzer 5.0.0.1 (`lib/Alloy-5.0.0.1.jar`), i.e. a parser and type checker for
the Alloy language, the translation to Kodkod, and a SAT solver. Until it exists, package `server` cannot compile.

The Java signatures were read from that jar with `javap`; packages are below `edu.mit.csail.sdg`.

## Functions and objects

| Java | Go call in port/server |
|---|---|
| `new alloy4.A4Reporter()` | `alloy.NewA4Reporter() *A4Reporter` |
| `static CompModule parser.CompUtil.parseEverything_fromString(A4Reporter, String) throws Err` | `alloy.CompUtil.ParseEverything_fromString(reporter, string) *CompModule` |
| `new translator.A4Options()` | `alloy.NewA4Options() *A4Options` |
| `static SatSolver translator.A4Options.SatSolver.parse(String)` | `alloy.SatSolver.Parse(string)`; result only passed to `SetSolver` |
| `static A4Solution translator.TranslateAlloyToKodkod.execute_command(A4Reporter, Iterable<Sig>, Command, A4Options) throws Err` | `alloy.TranslateAlloyToKodkod.Execute_command(reporter, []*Sig, command, options) *A4Solution` |

## Methods

| Java | Go call in port/server |
|---|---|
| `CompModule.getAllCommands(): ConstList<Command>` | `world.GetAllCommands()`, a slice of commands |
| `CompModule.getAllReachableSigs(): ConstList<Sig>` | `world.GetAllReachableSigs() []*Sig` |
| field `A4Options.solver` | `options.SetSolver(solver)` |
| field `A4Options.skolemDepth: int` | `options.SetSkolemDepth(1)` |
| field `A4Options.noOverflow: boolean` | `options.SetNoOverflow(true)` |
| field `A4Options.unrolls: int` | `options.SetUnrolls(-1)` |
| `A4Solution.satisfiable(): boolean` | `solution.Satisfiable() bool` |
| `A4Solution.getAllReachableSigs(): SafeList<Sig>` | `solution.GetAllReachableSigs() []*Sig` |
| `A4Solution.getAllAtoms(): Iterable<ExprVar>` | `solution.GetAllAtoms() []*ExprVar` |
| `A4Solution.eval(Sig.Field): A4TupleSet` | `solution.EvalField(*Field)`, a slice of tuples |
| `A4Solution.eval(Sig): A4TupleSet` | `solution.EvalSig(*Sig)`, a slice of tuples |
| field `Sig.label: String` | `sig.Label() string` |
| `Sig.getFields(): SafeList<Sig.Field>` | `sig.GetFields() []*Field` |
| field `Sig.Field.label: String` | `field.Label() string` |
| field `ExprVar.label: String` | `atom.Label() string` |
| `ExprVar.type(): ast.Type` | `atom.Type()`, with static type exactly `interface{ String() string }` or assignable to it |
| `A4Tuple.arity(): int` | `tuple.Arity() int` |
| `A4Tuple.atom(int): String` | `tuple.Atom(int) string` |

`*Field` and the tuple type are converted with `rt.Up` to `server.AlloyField` and `server.A4Tuple`, so they must implement
`Label() string` and `Arity() int; Atom(int) string`.

Methods that `throws Err` must panic with a value implementing `error`: `generateAlloyModel` catches it and puts `rt.Str(e)`,
the Java `toString`, into the rejection sent to the client.
