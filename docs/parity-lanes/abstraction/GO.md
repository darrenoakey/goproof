# go statements, type values and channel values: what upstream checks

From Gobra v26.09 (`d2c5af5`) and Silver (`f02e701`), read only; nothing has been run.
Paths are under `src/main/scala/viper/gobra`.

## `go f(a)`

| | Rule | Source |
|---|---|---|
| Checked | all of `requires` and `preserves` at `a`, as one exhale with values from before it | `translator/encodings/typeless/CallEncoding.scala:81-120`, `ast/frontend/Ast.scala:926-929` |
| Given up | what they hold, in the amounts that are written, also for a pure `f` | the same |
| Gained | nothing: no `ensures`, no result | the same; `ast/internal/Program.scala:431-433` has no targets |
| Error | `precondition_error:go_call_precondition_error` at the statement, whatever fails | `CallEncoding.scala:117`, `reporting/VerifierError.scala:547` |
| What may stand there | a call of a function, a method or a closure | `frontend/Desugar.scala:1839-1870`, `frontend/info/implementation/typing/StmtTyping.scala:148`, `property/Executability.scala:15-28` |
| `init` | not callable, a `type_error` | `typing/ExprTyping.scala:306-308` |

- **Arguments** are put into the exhaled assertion. An argument that no clause uses is
  never evaluated, so `go f(*x)` without permission to `x` may pass in Gobra, and so may
  a pure call, `x.(T)` or `==` of interfaces whose condition fails. Any argument that
  adds a condition leaves the function undecided here (`controls/go-argument.gobra`).
- **Termination.** Nothing is asked. Viper compares measures, and draws the call graph,
  at method calls only (`plugin/standard/termination/transformation/MethodCheck.scala:66`
  and `:277`), and `go` is an exhale. So a function with `decreases` may start one that
  never ends, and may start itself.
- **Interface methods.** The nil check is added to the method's encoding
  (`InterfaceEncoding.scala:94-103`), which `go` does not use: it looks up the declared
  `requires`. So `go i.m()` with a nil `i` passes in Gobra and panics in Go. Refused here.
- **Ghost.** A ghost callee is a `type_error` (`typing/ghost/separation/GhostWellDef.scala:82-95`),
  and so is a ghost argument for a parameter that is not ghost.
- **`defer`** is another statement (`Desugar.scala:1872-1893`); its call runs at the end
  of the function as a call. Nothing of it applies here.
- **Refused for now**: closures, methods of interfaces, built-in methods of channels, a
  `go` in a loop (the executor asks for it, see REQUESTS.md), and one that leads back to
  its own function in a file with termination measures.

## Type values

`type[T]` and `typeOf(i)` are terms of one sort; `==` and `===` are equality of terms
(`InterfaceEncoding.scala:226-247`; typing `ghost/GhostExprTyping.scala:117-129` and
`:309-311`). INTERFACES.md says when two types differ. `isComparable(t)` is known for each
type that has no interface in it (`ast/internal/theory/Comparability.scala`).

- **A channel type has no direction** in a type value (`ast/internal/Program.scala:1657`,
  `theory/TypeHead.scala:73` and `:104`), so `type[chan int] == type[<-chan int]` should
  hold in Gobra, and does not in Go. A type with a one-way channel in it is refused.
- **`typeOf(i) == T`** without `type[..]` is allowed (`ExprTyping.scala:148`). The core
  refuses a type as a value; three files use it.

## Channel values

A channel is an integer with nothing known of it, and nil is 0, for each direction and
element type (`translator/encodings/channels/ChannelEncoding.scala:26-31` and `:51-55`).
Converting it to a one-way channel changes nothing. `==` is equality.

`c.SendChannel()` and the other built-in predicates are abstract instances with the
channel as their argument (`encodings/typeless/BuiltInEncoding.scala:683-700`), one
predicate for each element type, not for each direction. `make`, send, receive and the
built-in methods are not lowered yet.
