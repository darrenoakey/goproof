# GoProof Solver (experimental)

A directly importable, pure-Go decision module. It has no dependency on
GoProof, Gobra, the JVM, cgo or any solver executable. It provides SAT, bounded bit-vector logic, an incremental integer difference fragment, and exact linear integer combinations. It is **not** a general SMT solver, a Z3 port, or a complete Gobra backend. A satisfying assignment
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

The `idl` subpackage decides Boolean combinations of exact mathematical
integer differences `x - y <= k` using `math/big`; it does not truncate
values to a word width. It supports push/pop, scoped and global symbols,
independent model checking, and resource limits that yield unknown. Its
`idl/smtlib` subpackage runs a strict streaming subset of SMT-LIB QF_IDL.
It rejects unknown commands and options rather than pretending they worked.
The finite `bv` and unbounded `idl` fragments are distinct tools.

For example, constrain delivery to happen at least 30 time units after pickup:

```go
var timeline idl.Session
if err := timeline.DeclareInt("pickup"); err != nil { return err }
if err := timeline.DeclareInt("delivery"); err != nil { return err }
if err := timeline.Assert(idl.Le("pickup", "delivery", big.NewInt(-30))); err != nil { return err }
result, err := timeline.Check(ctx)
```

The `lia` package decides supported combinations of unbounded linear
integer inequalities. `lia.Solve` handles a conjunction; `lia.Find` accepts
CNF with linear theory atoms. Exact rational elimination followed by integer
splits never substitutes a finite width or cutoff for mathematical integers.
Units beyond its complexity cap yield unknown. Nonlinear products,
quantifiers and uninterpreted functions remain separate, unsupported theories.
The current text adapter interprets QF_IDL only; LIA has a Go API.

Gini is pinned by version and Go module sums. See [NOTICE](NOTICE) and the
[upstream MIT license](licenses/gini.txt). This module's original code is
licensed under [Apache-2.0](LICENSE).

The development `euf` package decides ground equality with uninterpreted
sorts and total functions via sort-safe congruence closure and Boolean SAT.
It exposes independently replayed models; it does not yet combine ground
UF with integers, permissions, triggers or quantified theories.

The development EUF API can add verified ground instances of a small
universal equality fragment. A bounded set of instances alone never counts as
SAT: the resulting finite total interpretation must satisfy every original
axiom on every tuple in its domain, or the result is unknown. This is not
Silicon's quantified trigger engine. The finite bit-vector API also supports
integer division/remainder with explicit zero-divisor semantics and exact
representability predicates.

`uflia` combines unbounded linear integer arithmetic and ground UF by agreeing
on all equality relationships between shared integer terms. It is a bounded
search without bounds on mathematical values; its theory budgets can still
return unknown. It is not the full Silicon SMT input language and does not
implement arithmetic quantifiers or general Viper sorts.
