# Requests of the inventory lane

All three were read from source, and so were the fixes. Nothing was run. All are for `integrator`.

| # | Where | Finding | State |
|---|---|---|---|
| 1 | `cmd/goproof-native/package.go`, `verifyPackage` | Refused functions did not count, so a file with one provable and one refused function was `proved` | fixed, `74df938` |
| 2 | `F/raw_jump.go`, `checkStatement` | A call statement `bar()` was refused since `d061b02`; the pinned `unqualified_import/functions/main1.gobra` would have become undecided | fixed, `74df938` |
| 3 | `V/dependencies.go`, `NewProver`; `F/calls.go`, `validateCallDAG` | Functions were keyed by package clause and name, last one wins: an imported `main.f` could stand in for the root's `main.f` | fixed, `f75ff7c` |

No request is open.
