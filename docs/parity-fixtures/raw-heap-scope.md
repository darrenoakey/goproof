# Raw Gobra short declarations in heap bodies

The unchanged `defer-simple-01.gobra` uses `n := 1` at line 66, captures
`n` in a defer at line 67, and uses `n := 2` and `n := 3` at lines 68 and 70.
These are **not** nested scopes. Gobra v26.09 treats the latter two as
assignments to the existing local, unlike the Go requirement for at least
one new identifier in a short declaration.

Pinned source evidence:

- [NameResolution.scala, lines 185–202][name] enters/leaves lexical scopes,
  binds an unknown-form identifier only if it is not already defined in the
  current scope, and keeps parameters and the function body in the same scope.
- [SymbolTable.scala][symbols] uses Kiama `Environments`; Gobra's [build file][build]
  pins Kiama `2.3.0`. `isDefinedInScope` in the [2.3.0 sources][kiama] examines
  only the current scope (`case s :: _ => s contains i`).
- [AmbiguityResolution.scala, line 18][ambiguity] identifies a new
  definition when that name is not defined in the current scope.
- [StmtTyping.scala, lines 85–91][typing] has a TODO for requiring a new name,
  but checks assignable values. [Desugar.scala, lines 1045–1073][desugar]
  initializes actual definitions and uses the existing assignee otherwise.
  These are inspection results; no JVM/reference re-execution was performed.

Before Go-type-checking a raw heap body, the adapter normalizes only
one-name `:=` statements already bound by a prior short declaration in the
same supported lexical block. It changes the AST token, not the bytes or
source offsets. Parent-block locals still shadow in a new block; compiler
objects identify all scoped bindings and defer captures their values at
registration, not a mutable local slot. Multi-name forms, formal rebinding
and shadowing, different local cell types, and unmodeled control forms fail
closed. Ordinary annotated `.go` goes directly through Go's rules. Its
same-scope single-name `:=` still fails, as do actual duplicate `var`
declarations and incompatible assignment types in raw input.

The unchanged reference now passes raw scanning and executable type checking.
It still fails closed at `8:9`: its default mode is **unchecked integer heap**,
not the currently supported checked mode. Enabling checked overflow here
would change the reference. Trailing source after explicit return is still
not modeled. Independent checked cases exercise deferred capture, same-scope
updates, lexical and branch shadows, and explicit invalid redeclarations
without changing the pinned matrix. Strict remains 18 of 25 matched, seven
unsupported, exit 1.

[name]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/info/implementation/resolution/NameResolution.scala#L185-L202
[symbols]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/info/base/SymbolTable.scala
[build]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/build.sbt#L38
[kiama]: https://repo.maven.apache.org/maven2/org/bitbucket/inkytonik/kiama/kiama_2.13/2.3.0/kiama_2.13-2.3.0-sources.jar
[ambiguity]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/info/implementation/resolution/AmbiguityResolution.scala#L18
[typing]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/info/implementation/typing/StmtTyping.scala#L85-L91
[desugar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L1045-L1073
