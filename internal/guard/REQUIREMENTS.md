# GUARD-RESULT-INDEX

The call-lowering path must read a call's result slot only when the callee
declares exactly one result. Reading slot zero of a void callee (empty tuple)
is the defect that crashed the verifier. `ResultIndex` is the production
guard: it returns `ok` only for arity 1, and `index` 0 only when ok.

Properties:
- `ok` implies arity is exactly 1 and the index is 0.
- arity 1 implies `ok` (the guard does not wrongly refuse a real result).
- any other arity, including negative, implies `!ok`.

# GUARD-VERDICT-DISCHARGED

A verification goal counts as discharged only when the solver returns
`UNSAT` for its violation. `SAT` (a counterexample) and `Unknown` (undecided,
limit, or error) must NOT count as a proof. The solver's `Status` is a string
whose only values are `SAT`, `UNSAT` and `Unknown` (the zero value); there is
no negative or out-of-range status, so the contract is stated over exactly
those three. The native frontend's verified subset admits only the `time`
import, so the proved predicate takes a plain three-value domain. The real
`solver.Status` is mapped into it by `GUARD-STATUS-MAPPING` below.
The verifier reports "proved" only when every goal is discharged,
so this predicate is the gate that keeps unknown/unsupported from passing.

# GUARD-STATUS-MAPPING

The solver's `Status` must be mapped into the verdict domain without ever
turning a non-proof into a proof. `SolverOutcome` receives whether the status
equals `UNSAT` and whether it equals `SAT`.

Properties:
- `UNSAT` alone maps to Discharged.
- `SAT` alone maps to Refuted, distinct from both other outcomes.
- neither (Unknown or any unrecognised status) maps to Undecided.
- both at once is contradictory and maps to Undecided.

The two equality tests against the real solver constants are made by
`solverOutcome` in `internal/nativegobra/prove.go`. They are outside the
verified subset (strings, imports) and are covered by a regression test, not
by this proof.

# GUARD-PERMISSION-POSITIVE

Reading a location, and keeping its value across a call, needs a positive
amount of permission. `PermissionPositive` receives the sign of the exact part
and whether an unknown positive part, left by a wildcard, is also held.

Properties:
- an unknown positive part alone is positive.
- a positive exact part alone is positive.
- neither means there is no permission.

# GUARD-PERMISSION-COVERS

Giving permission away, and writing (which demands all of it), is allowed only
when the held amount covers the demand. `PermissionCovers` receives the sign of
held minus demanded for the exact parts, whether the held amount is positive,
and whether the demand is a wildcard.

Properties:
- a wildcard demand is covered exactly when something is held.
- an exact demand is covered exactly when the exact parts suffice. An unknown
  held part never counts towards it.

The exact arithmetic that produces the signs (`math/big`, in
`internal/nativegobra/heap/amount.go`) is outside the verified subset. It is
tested, not proved.
