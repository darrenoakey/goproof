# Exact-source proof: the permission guards

Two production predicates in `internal/guard/permission.go` are proved. The
record permission lane calls them through `internal/nativegobra/heap/amount.go`
for every read, write, call and postcondition, and to decide whether a value
survives a call.

| Obligation | Function | VCs |
|---|---|---|
| `GUARD-PERMISSION-POSITIVE` | `PermissionPositive` | 3 |
| `GUARD-PERMISSION-COVERS` | `PermissionCovers` | 8 |

## Why this is not circular

The predicates take only integers and Booleans, so their proof goes through the
scalar path and never through the permission lane that uses them. As a direct
check, a binary built from commit `8aef835`, which contains neither function,
proves the same source against the same contracts.

## Wrong bodies are refuted

Each variant keeps the frozen contracts and changes one expression.

| Variant | Fault | Counterexample |
|---|---|---|
| `permission-zero-is-positive` | no permission allows a read | `sign = 0`, `some = false` |
| `permission-unknown-pays-exact` | a wildcard remainder allows a write | negative `spare`, `positive = true` |
| `permission-wildcard-from-nothing` | a wildcard is taken from nothing | `positive = false`, `wildcard = true` |

## Not established

- The fraction arithmetic in `amount.go` is `math/big` and is tested, not proved.
- The permission lane that calls the guards is not proved.
- The solver, encoders, extractor and contract semantics remain trusted. This is
  not a self-proof of the verifier.
