# The three shared-index rows

All three match. This page's semantics, its blocked-caller rule and both oracles
were committed before the verifier supported slices.

| Row | `incr` | `client` |
|---|---|---|
| `shared-index-simple` | proved | proved |
| `shared-index-impl-error` | `assignment_error:permission_error`, line 17 | no diagnostic |
| `shared-index-spec-error` | `invariant_not_well_formed:permission_error`, line 15 | no diagnostic |

## What is supported

- one `[]int` parameter per function, `int` parameters, and shared `[N]int`
  locals, with full permission to a whole slice in the exact form
  `forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])`;
- value clauses, quantified or not, that compare an element at the bound variable;
- loops that are not nested, with several invariants;
- reads and writes at a variable index, and slices of a shared array cut at
  constants, also in assertions.

Refused as unsupported: fractional permission to slices, other quantified forms,
branches, `break`, `range`, nested loops, results, slice variables, `append`,
`make`, and `--overflow`.

## Semantics

Read from Gobra's desugaring at the pinned commit and from Silicon's executor.

- A slice is a view (array, offset, length). `a[lo:hi]` shares cells with `a`.
- `s[k]` needs `0 <= k && k < len(s)` and permission to that cell. Outside the
  bounds there is no permission, so both failures are permission errors.
- Contracts name the original arguments. `old` reads the entry state.
- A loop is checked in this order, and a function stops at its first failure:
  1. each invariant is well formed in an arbitrary state in which the ones before
     it hold, with every variable the loop assigns forgotten;
  2. the invariants hold on entry;
  3. from an arbitrary state in which they hold and the guard is true, the body
     runs and the invariants hold again;
  4. after the loop, the invariants hold and the guard is false.
- Permission not mentioned by the invariants is unavailable in the body and comes
  back, with its values, after the loop.

## Proof and refutation are separate

- **Proof**, for any length: every `forall` that is assumed is used only at the
  indices the obligation mentions. That weakens the assumptions, so an
  unsatisfiable negation is a proof. A satisfiable one decides nothing.
- **Refutation**, for one length from 0 to 3: every assumed `forall` is used at
  every index of the slice as well. Nothing is weakened, so a satisfying state is
  a real counterexample to the obligation, and it is replayed.
- If neither succeeds the function is `unknown`.

## Blocked callers

In both negative rows upstream reports nothing for `client`, whose callee is
refuted. Today a blocked caller is accepted only if its obligations also hold
without its callees' promises. `client` cannot meet that, because
`a == {1, 2, 6, 10}` follows only from what `incr` promises.

The danger in using a promise from a refuted callee is that it may be impossible.
An impossible promise makes everything after the call hold vacuously and hides
the caller's own faults. So the second way to be accepted is that every promise
the caller uses is **possible at that call**: from every state that reaches the
call, some result values make every `ensures` true, with everything the caller
kept unchanged. Then no execution of the caller is cut off.

It is established by construction, never by a failed search: each value clause
must give one forgotten cell an explicit value that mentions no other forgotten
cell, and whatever is left must be true after substituting those values.
`ensures false`, two clauses that disagree about a cell, and a claim about a cell
the caller kept all fail this. So does any promise that reads an element at an
index that is not a known number, because which cell that is may itself depend on
a forgotten one. Anything the construction cannot settle is not
accepted.

This changes no verdict. The caller stays `unknown`, and the refuted callee must
still match its own pinned diagnostic. Only the lane for these rows offers this
evidence. The rule for every other lane is unchanged.

## Oracle

`oracle/shared_index_oracle.py` shares no code with the verifier. It varies the
loop of `shared-index-simple` in 144 ways and decides each by enumerating states
with up to three elements. Its counterexamples are real. Its `proved` means only
that no such small state fails, so it can refute a verifier but not certify one.
It reproduces the upstream outcome of `incr` in all three rows.

`oracle/shared_client_oracle.py` covers the callers: 150 programs that pass
slices of shared arrays with constant bounds, decided exactly, including callers
of a function whose postcondition is false.
