# Exact-source proof: the result-arity guard in the call-lowering path

This closes the mapping gap left by the predicate self-verification
(`AUDIT-MATRIX.md`). There, the proved functions were a faithful *copy* of the
lowering's intent. Here the proved function is **the production guard the
lowering actually calls.**

## The integration — real caller, real code

`internal/nativegobra/front/raw_array_local.go` lowers a call to a local
function. It now reads the callee's result slot **only** through the guard:

```go
index, ok := guard.ResultIndex(sig.Results().Len())
var res *types.Var
if ok {
    res = sig.Results().At(index)
}
```

`guard.ResultIndex` (`internal/guard/result.go`) is annotated with the
contract `GUARD-RESULT-INDEX` and is the function the verifier proves. This is
not a disconnected model: the lowering imports and calls it, and the build
fails if the guard is removed.

The other `Results().At(i)` in the same file (line 315) is inside
`for i := 0; i < sig.Results().Len(); i++` — a declaration walk bounded by the
tuple's own length. It cannot read an empty tuple and is not the defect path.

## Three proofs under ONE frozen contract

The contract text and its `contract_sha256` are byte-identical across all
three (verified: 1 distinct hash). Only the function body differs.

| Variant | Body | Verdict | Counterexample |
|---|---|---|---|
| **Real fixed source** | `if arity == 1 { index = 0; ok = true }` | **proved** (exit 0, 10 VCs) | — |
| **Original unsafe arm** | `if arity != 0 { index = 0; ok = true }` | **refuted** (exit 1) | `arity = 3` |
| **Guard removed** | `index = 0; ok = true` | **refuted** (exit 1) | `arity = 0` |

Each counterexample is the exact bug it should be. `arity = 3` is a
multi-result callee the unsafe arm wrongly reports as one readable result.
`arity = 0` is a void callee whose empty tuple the unguarded code would
index — the nil dereference that crashed the verifier.

## What this does and does not establish

**Established:** the production guard satisfies its contract; the verifier
decides it correctly; the two ways of getting the guard wrong are each
refuted with the precise counterexample; and the guard is genuinely wired
into the lowering, not substituted.

**Not established — the remaining mapping gap:**
- The guard is proved; **the lowering that calls it is not.** The contract
  covers `ResultIndex`, not `raw_array_local.go`. A proof that the lowering
  *honours* `ok` at every call site would need the lowering itself in the
  verified subset, which it is not (it does AST/type manipulation beyond the
  supported fragment). The wiring is shown by the import and the single
  call site, which is reviewable, not machine-checked.
- Only the result-arity guard is covered. The lowering has other decisions
  (array-vs-scalar results, argument binding, contract clauses) that are
  **not** proved here.
- The verifier's own soundness is not established by any of this: a green
  verdict rests on the trusted SAT backend, encoders, extractor, contract
  semantics and verdict plumbing named in `AUDIT-MATRIX.md`.

## Trusted components (unchanged)

SAT backend (Gini v1.0.4); bit-vector and exact-linear encoders; frontend
extractor (`go/types`, raw scanner, contract parser); contract semantics;
verdict plumbing. No independent checker was used. No JVM, cgo, or external
solver anywhere in this path.

## Reproduce

```sh
go build -o /tmp/goproof-native ./cmd/goproof-native
/tmp/goproof-native check -dir internal/guard                    # proved, exit 0
/tmp/goproof-native check -dir selfverify/guard-unsafe            # refuted, exit 1
/tmp/goproof-native check -dir selfverify/guard-removed           # refuted, exit 1
```
