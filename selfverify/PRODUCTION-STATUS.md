# Exact-source proof: the solver status mapping

Third production-source slice, closing the link `PRODUCTION-VERDICT.md` left
open. The bit-vector goal loop in `internal/nativegobra/prove.go` maps each
`solver.Status` through `guard.SolverOutcome` before it decides anything:

```go
func solverOutcome(status solver.Status) int {
	return guard.SolverOutcome(status == solver.UNSAT, status == solver.SAT)
}
```

The verified subset has no strings and no imports except `time`, so a function
taking `solver.Status` cannot be proved. The decision was therefore moved into
the guard package, and only the two equality tests stay at the call site. The
loop reads the same mapped outcome for "discharged" and for "refuted".

## Results under one frozen contract

Contract `GUARD-STATUS-MAPPING`, hash
`3fa13615f906b9245d307ff8ad165601d8f98f87bd46e300fd2dd6d44e2cdc5a`.
Each variant changes only the body.

| Variant | Fault | Verdict | Counterexample |
|---|---|---|---|
| `internal/guard` | none | proved, 16 VCs | |
| `status-swapped` | UNSAT and SAT exchanged | refuted | unsat, not sat |
| `status-failopen` | undecided counts as discharged | refuted | neither |
| `status-conflated` | refutation reported as undecided | refuted | sat, not unsat |

`TestSolverOutcomeRealStatus` covers the two equality tests with the real
constants, the zero value and unrecognised strings. It is a test, not a proof.

## Array lane repair

The full native test run exposed a fault left by the two previous slices: any
`=` in a file with a fixed array type selected the array-local lane, which
refused programs the mathematical lane proves. The lane is now selected only
by `var`, a cell store, or a whole-array value. The effect was refusals, never
a false proof.

## Not established

- The goal loop itself, and the two equality tests, are not proved.
- `linear.go` and `opaque.go` compare `solver.Status` directly and do not use
  this guard.
- The solver, encoders, extractor and contract semantics remain trusted.

## Reproduce

```sh
goproof-native check -dir internal/guard                # exit 0
goproof-native check -dir selfverify/status-swapped     # exit 1
goproof-native check -dir selfverify/status-failopen    # exit 1
goproof-native check -dir selfverify/status-conflated   # exit 1
```
