# deps/z3: binding to the stock Z3 library

Package `z3` calls an unmodified upstream `libz3` through its public C interface `z3.h` (cgo). It holds no solver code. It
replaces the Java API `com.microsoft.z3` for `silicon/decider_z3_prover_api.go` and `silicon/decider_term_to_z3_api_converter.go`,
the two files behind `--prover=Z3-API`, and provides only what they use. Silicon's default prover `Z3` does not come here: it
runs the stock `z3` executable over standard input and output.

Reference: Z3 tag `z3-4.16.0` (commit ddb49568d3520e99799e364fb22f35fc67d887b1), `src/api/java/*.java`, `NativeStatic.txt`,
`scripts/update_api.py`, `src/api/z3_api.h`. Compared by reading. Nothing has been compiled or run.

## Library

* Needed to build and to start any program that contains package `silicon`: `z3.h` and `libz3`. No JVM and no `libz3java`.
* Silicon pins Z3 4.16.0. With a newer version it reports `Silicon might not work with ...` and goes on, as upstream does.
* The package only says `-lz3`. The build environment selects the installation, for example an unpacked upstream release:
  `CGO_CFLAGS=-I$Z3/include CGO_LDFLAGS="-L$Z3/bin -Wl,-rpath,$Z3/bin"`.
* The C signatures of all functions used are the same in 4.16.0 and 5.5.0 (`tools/z3sig.py`, and `z3_ast_containers.h` by eye).
  That says nothing about parameter names or solver behaviour.

## Behaviour taken from the Java API

* Errors: a handler that does nothing replaces Z3's default one, which calls `exit(1)`. The error code is checked after every
  call, except after the `dec_ref` functions, and thrown as `*Exception` (`Z3Exception`) with Z3's message.
* Reference counts: an object is released after the garbage collector has found its owner dead, but only while the next
  object of the same context is created, or by `Close`. One goroutine at a time may use a context.
* `Equals` and `HashCode` of terms, sorts and declarations are those of Z3. A `Symbol` has equality but no hash code, as in Java.
* Terms print in SMT-LIB 2 form. Numerals print as `Z3_get_numeral_string`.
* Overloads: `MkConst2` is `mkConst(FuncDecl)`; `AddBool`, `AddInt`, `AddDouble` and `AddString` are `Params.add`.

## Differences

* Java creates one class per sort. Here a term is a `BoolExpr`, a `*Quantifier`, a `*RatNum` or a plain `Expr`, which is all that
  Silicon distinguishes.
* A missing library stops the program at start. Java fails when the Z3 API is first used.
* Z3's strings are taken as UTF-8 bytes; JNI reads them as modified UTF-8. They only differ for NUL and for characters outside
  of the Basic Multilingual Plane.
