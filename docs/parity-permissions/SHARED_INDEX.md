# Staged: the three shared-index rows

These rows are refused as unsupported. Nothing here is implemented. This page and
`oracle/shared_index_oracle.json` were written before any verifier work on them.

| Row | `incr` | `client` |
|---|---|---|
| `shared-index-simple` | proved | proved |
| `shared-index-impl-error` | `assignment_error:permission_error`, line 17 | no diagnostic |
| `shared-index-spec-error` | `invariant_not_well_formed:permission_error`, line 15 | no diagnostic |

## What is missing, in order

1. **Quantified contracts over a slice**: `forall k int :: 0 <= k && k < len(s)
   ==> acc(&s[k])`, and value clauses with `old(s[k])`, for an unknown length.
2. **A loop with several invariants**: each must be well formed in an arbitrary
   state allowed by the ones before it, then established, then preserved.
3. **Reads and writes at a variable index**, with the write framed away from
   every other index.
4. **Slices of a shared array**: `a[2:]` shares cells with `a`, so the call must
   change `a[2]` and `a[3]` and frame `a[0]` and `a[1]`.
5. **Slice expressions in assertions**: `a[2:][0] == a[2]`.

Steps 1 to 3 decide `incr`. Steps 4 and 5 decide `client`.

## A decision this needs

In both negative rows upstream reports nothing for `client`, whose callee is
refuted. The matrix accepts a blocked caller only if its obligations also hold
without its callees' promises. `client` cannot meet that: `a == {1, 2, 6, 10}`
follows only from what `incr` ensures. Matching these rows needs another way to
show that a caller hides no fault, for example that what the callee promises is
satisfiable at each call. The present rule must not simply be dropped, because
`ensures false` would hide faults again.

## Oracle

`oracle/shared_index_oracle.py` shares no code with the verifier. It varies the
loop of `shared-index-simple` in 144 ways and decides each by enumerating states
with up to three elements. Its counterexamples are real. Its `proved` means only
that no such small state fails, so it can refute a verifier but not certify one.
It reproduces the upstream outcome of `incr` in all three rows.
