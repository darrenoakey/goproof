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
import, so the proved predicate takes a plain three-value domain and the
production caller maps the real `solver.Status` into it. That mapping
(`solverOutcome`, in the verifier's own `prove.go`) is the trust boundary
this slice does not machine-check; an unrecognised status maps to Undecided
and can never pass. The verifier reports "proved" only when every goal is discharged,
so this predicate is the gate that keeps unknown/unsupported from passing.
