# Deferred calls: verified scalar subset and heap boundary

The pinned Gobra v26.09 [defer encoding][encoding] captures each argument
into an exclusive temporary, records branch-local activation, then applies
each active call in reverse source order at the end of the method body. Its
raw ordering key is the line number alone. Native raw verifies only distinct
registration lines; native Go uses actual registration order, including when
statements share a line. Loops or unimplemented control transfers do not
inherit this support.

The native frontend resolves an ordinary direct, loop-free, local void
callee and captures only scalar arguments. It verifies argument definedness
at registration, evaluates return expressions before invoking pending calls,
and checks each deferred precondition in LIFO order on that path before
checking the caller's postcondition. All callees must independently verify;
a deferred summary is not a source of caller heap facts. Within this
fragment the callee cannot modify the caller's result binding. Closing braces
and explicit returns both run the stack. Raw `pure` expression calls,
closures, methods, indirect or recursive calls, panic/recover, heap effects,
permissions, aggregates and deferred stores are refused, not approximated.

The ordinary tests in `internal/nativegobra/defer_test.go` cover captured
arguments changed before return, both explicit exit and fallthrough, branch
isolation, two failing callees where the last registration must fail first,
registration- and return-time arithmetic failures before invocation, an
unproved dependency, and checks of both true and false caller postconditions.

The original [`defer-simple-01.gobra`](reference/defer-simple-01.gobra)
remains unchanged and **unsupported**. It combines integer pointer writes,
`acc(x)` on each call, `old(*x)`, a conditional heap postcondition using `?:`,
and an explicit return with trailing code. To support it, the frontend needs
raw heap contract parsing (including conditional expressions), typed integer
cells, explicit entry snapshots, and separate provenance for return-time heap
values versus registration-time captured scalars. The defer stack then needs
modular permission transfer: check and consume the required resources against
the current exit heap, execute or instantiate the already-verified callee on
that pre-heap, and return only the permissions and facts in its postcondition.
Do not compare to the caller's entry snapshot in place of a deferred callee's
entry, or grant missing permissions based on a later call. Raw dead code
needs type checking and proper nonexecution handling. Broader predicates,
heap aliases and quantified/frame reasoning remain separate gaps.

[encoding]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/typeless/DeferEncoding.scala
