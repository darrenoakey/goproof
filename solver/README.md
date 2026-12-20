# GoProof Solver (experimental)

A directly importable, pure-Go finite SAT module. It has no dependency on
GoProof, Gobra, the JVM, cgo or any solver executable. This is **not** an
SMT solver, a Z3 port, or a complete Gobra backend. A satisfying assignment
is checked against the input clauses; UNSAT relies on the pinned Gini engine.

The prerelease version is `v0.1.0-alpha.1`:

```sh
go get github.com/darrenoakey/goproof/solver@v0.1.0-alpha.1
```
Package `github.com/darrenoakey/goproof/solver` accepts integer CNF literals
and returns `SAT` with a readable model, `UNSAT`, or `Unknown` with an error.
For example, require exactly one mode when scheduling a job:

```go
r, err := solver.Solve(ctx, solver.CNF{
    Variables: 2,
    Clauses: [][]solver.Literal{{1, 2}, {-1, -2}},
})
if err == nil && r.Status == solver.SAT {
    automatic, _ := r.Model.Value(1)
    fmt.Println(automatic)
}
```

Solves are isolated from one another, capped cooperatively at five seconds by
default, and reject inputs over 100,000 variables, 500,000 clauses or 1,500,000
literal occurrences. Callers can lower the deadline with a context and should
separately enforce any strict process memory/CPU limits. Limits, invalid
inputs and cancellation never count as UNSAT. The API does not translate
integers, heaps, permissions, predicates, quantifiers, or inference rules.

The `bv` subpackage compiles a small quantifier-free fixed-width fragment
(Boolean formulas, comparison, arithmetic and explicit range tests) into SAT.
It also returns raw bit-pattern models. Resource limits are non-decisions.

Gini is pinned by version and Go module sums. See [NOTICE](NOTICE) and the
[upstream MIT license](licenses/gini.txt). This module's original code is
licensed under [Apache-2.0](LICENSE).
