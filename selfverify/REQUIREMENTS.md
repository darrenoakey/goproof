# GoProof self-verification: result arity and index slice

These obligations are authored **before** the verifier is pointed at its own
source. They describe the result-binding code path in
`internal/nativegobra/front/raw_array_local.go` — the function that lowers a
call to a local function and binds its result — which is exactly the path
where a void-call nil dereference was found and corrected.

## Why this slice

A verifier that indexes a result tuple without first checking its arity
will crash (as this one did) or, worse, read a neighbouring slot and bind a
value that no callee produced. The obligations below pin the properties
that make that path safe, independent of how it is implemented.

## Obligations (authored first)

| ID | Requirement | Property |
|---|---|---|
| ARITY-1 | A callee with **zero** results must not read any result slot. | Result access is guarded by arity; no index into an empty tuple. |
| ARITY-2 | A callee with **one** scalar result binds exactly that result. | The bound term is the callee's declared result, not a parameter or a neighbouring slot. |
| ARITY-3 | A callee with **one** array result binds exactly `len` cells, no more. | Cell count equals the declared array length. |
| ARITY-4 | A callee with **more than one** result is rejected, never partially bound. | Unsupported, not a proof. |
| INDEX-1 | A constant index `k` with `0 <= k < len` reads cell `k`. | The read cell is the one the index names. **Spec corrected:** the first draft used `k < lo+n`, which the verifier refuted by counterexample (`lo+n` overflows int64). The binding now uses `k-lo < n`. **Second correction:** that draft was refuted too, because `k-lo` overflows for very negative `lo` even inside an implication (evaluating the antecedent evaluates the subtraction). The obligation now carries the real precondition `0 <= lo && 0 <= n && lo+n <= MaxInt64`. Both refutations are the self-verification lane working as intended: independently authored specs were found wrong by the verifier, not the reverse. |
| INDEX-2 | A constant index `k` with `k < 0` or `k >= len` is a checked failure, not a silent zero. | A bounds obligation is recorded and is false. |
| VOID-1 | A void call records a dependency and binds no result. | Dependencies include the callee; no result term appears. |
| VOID-2 | A define-from-call `x := f()` where `f` is void is rejected. | There is no value to bind; unsupported. |
| BIND-1 | `x := f()` where `f` returns an array aliases `x` to `f`'s result cells. | `x` and the result name the same cells (by-value copy). |

## What is a model and what is source

The verifier proves Go functions against contracts. The properties above are
about *verifier control flow*, which is not itself expressed as a Go
function with a contract. To verify them without pretending a scalar model
proves the real code, each obligation is discharged in one of two ways,
recorded per row in the audit matrix:

- **SOURCE** — a real Go function extracted from the verifier's own logic
  (the arity/index helpers), with a contract, proved by the verifier. The
  mapping gap is named: the helper is a faithful copy of the predicate, not
  the lowering code itself.
- **HARNESS** — exercised through the actual `goproof-native` entry point on
  a crafted input, asserting the observable verdict (proved / counterexample
  / unsupported). This is the entry point Darren uses.

Neither makes the verifier certify its own soundness. Trusted components are
named in the audit matrix.
