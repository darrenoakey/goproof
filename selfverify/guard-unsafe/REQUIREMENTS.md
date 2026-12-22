# GUARD-RESULT-INDEX

The call-lowering path must read a call's result slot only when the callee
declares exactly one result. Reading slot zero of a void callee (empty tuple)
is the defect that crashed the verifier. `ResultIndex` is the production
guard: it returns `ok` only for arity 1, and `index` 0 only when ok.

Properties:
- `ok` implies arity is exactly 1 and the index is 0.
- arity 1 implies `ok` (the guard does not wrongly refuse a real result).
- any other arity, including negative, implies `!ok`.
