# Requests of the inventory lane

The first three were read from source, and so were the fixes. Nothing was run. They are for `integrator`.

| # | Where | Finding | State |
|---|---|---|---|
| 1 | `cmd/goproof-native/package.go`, `verifyPackage` | Refused functions did not count, so a file with one provable and one refused function was `proved` | fixed, `74df938` |
| 2 | `F/raw_jump.go`, `checkStatement` | A call statement `bar()` was refused since `d061b02`; the pinned `unqualified_import/functions/main1.gobra` would have become undecided | fixed, `74df938` |
| 3 | `V/dependencies.go`, `NewProver`; `F/calls.go`, `validateCallDAG` | Functions were keyed by package clause and name, last one wins: an imported `main.f` could stand in for the root's `main.f` | fixed, `f75ff7c` |

## From `KEYS.md`

Read from the lanes at the commits that `KEYS.md` names. The counts are there too.

| # | To | Finding |
|---|---|---|
| 4 | `integrator` | No document gives the typing of `acc(e)` for a location to a lane. `form:acc` exists only for predicates and assertions. **Decided**: `types` |
| 5 | `frontend` | `raw_fe_walk.go` refuses every form with `Extra`, and `raw_fe_control.go` every such statement, before looking for a handler (**done**, `201dc3b`). So `form:func`, `form:as`, `form:implements` and `stmt:proof` of `abstraction` never run; `match` will meet the same |
| 6 | `frontend`, `flow` | `flowSharedFunction` is called by nobody, so several assignments, declarations and operators stay refused on the shared path. **Done**, `e9b85e9` |
| 7 | `heap` | `un:&` is registered for every operand, but refuses `&T{..}` and `&x` |
| 8 | `heap` | `RESOURCES.md` names the keys `call:acc`, `form:&` and `sel:field`, which the registry never asks for |
| 9 | `frontend` | The parser refuses 12 files that upstream parses: `KEYS.md`, "Files that the parser refuses" |
| 10 | `frontend` | A parse error is a refusal, never a verdict, so none of the 25 files that expect one can agree |
| 11 | `review` | `survey` takes no list of files. Please add `-files FILE`: the first field of each line that does not start with `#`, run in that order. `FIRST_RUN.txt` has this form. **Done**: it is on `native-parity-next` |
| 12 | `flow`, `abstraction` | The rewriting refuses a function that calls an interface method in its code: such an entity has a contract but no declaration (`flowShared.call`, `n.fn == nil`). Lowering interfaces does not help until it is allowed |
| 13 | `flow` | It also refuses `v, ok := m[k]`, `v, ok := <-c` and `v, ok := x.(T)` |
| 14 | `integrator` | V5 raises the report to `goproof-native-package-v2`. `docs/parity-packages/CONTRACT.md:49` and `docs/parity-packages/contract.py:158` still name `v1`, and `contract.py` fails every case until its `v1` is `v2`. In both, only that one string changes |
| 15 | `abstraction` | `T implements I` where `I` has no method (predicates only, or `any`) needs no proof, so `absProofs` calls `covers` for none (`raw_abs_call.go`, the loop over `own`), and `uncovered` (`raw_fe_load.go`) then refuses the file: "a member of kind implements was not turned into a check". `features/interfaces/embeddedInterfaces5.gobra` cannot agree until such a member counts as covered. `keys.py` does not see this refusal |
