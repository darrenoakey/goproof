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

## `low` and `rel`: what the files need

Question of the integrator: `form:low` (12 files) and `form:rel` (6) stand under `integrator`. From reading `d2c5af5`; nothing
was run. `U:` is `src/main/scala/viper/gobra/`, `T:` is `src/test/scala/viper/gobra/` of the checkout with the tests, and
`SIF` is `U:translator/transformers/hyper/SIFLowGuardTransformer.scala`.

**17 files, not 18**: `rel-simple01.gobra` uses both. Two `.go` files, `commitment.go` and `commitment-extended.go`, use `low` too;
`keys.py` reads only `.gobra`, and native refuses a `.go` target.

**The mode comes from the file alone.** The default is `off` (`U:frontend/Config.scala:73`, `:311`), and the configuration of the suite
sets no mode (`T:GobraTests.scala:51-68`). `##(...)` is merged first in `verify` (`U:Gobra.scala:216`, `:273-294`).

| Mode | What upstream does |
|---|---|
| `off` | `low` is a consistency error in a member with proof obligations, `rel` always (`SIF:497-527`) |
| `on` | A product of two runs made by Gobra: `low(e)` is e1 == e2 (`SIF:315`). **Each `if` and each loop also asserts that its condition is low** (`SIF:453`, `:464`), so a function with a branch may fail without any `low` in it |
| `extended` | Viper's `SIFPlugin` (`U:backend/ViperBackends.scala:35-41`, `U:translator/Translator.scala:42`). Branches are free |
| `rel(e, i)` | Typed as `e`. A type error unless the mode is `extended` and `--enableExperimentalHyperFeatures` is set, and also if `i` is not 0 or 1 (`U:frontend/info/implementation/typing/ghost/GhostExprTyping.scala:133-135`, `:314`) |

**Upstream runs all 17.** CI runs `sbt test` (`.github/workflows/test.yml:93-100`, `.github/test-and-measure-ram.sh`). `GobraTests` takes every
`.gobra` and `.go` file below `regressions` (`T:GobraTests.scala:31-33`, `U:frontend/PackageResolver.scala:26`). `build.sbt` filters none, and
none of the 17 has an `IgnoreFile`. So each annotation below is a tested expectation.

| File | Mode in the file | Expected | Group |
|---|---|---|---|
| `features/hyper_properties/rel-fail01.gobra` | none, so `off` | type error at 9 | A |
| `features/hyper_properties/rel-fail02.gobra` | extended, experimental | type errors at 13 and 15 (index 2 and 42) | A |
| `features/hyper_properties/rel-fail04.gobra` | on | type errors at 10 and 12 | A |
| `features/hyper_properties/rel-fail05.gobra` | extended | type errors at 10 and 12 (the flag is missing) | A |
| `issues/000991-2.gobra` | extended | `assert_error:assertion_error` at 11 | B |
| `features/hyper_properties/declassify-simple1.gobra` | on | `precondition_error` at 109 and 122 | B |
| `features/hyper_properties/major-predicate-simple01.gobra` | on | verified | C |
| `issues/000883.gobra` | on | verified | C |
| `issues/000850.gobra` | on | verified | C, with the second rule |
| `features/hyper_properties/adts-simple01.gobra` | on | verified | D |
| `features/hyper_properties/domains-simple01.gobra` | on | verified | D |
| `features/hyper_properties/termination-simple01.gobra` | on | verified | D |
| `features/hyper_properties/termination-extended-simple01.gobra` | extended | verified | D |
| `features/hyper_properties/rel-simple01.gobra` | extended, experimental | verified | D |
| `features/hyper_properties/simple1.gobra` | on | verified | D |
| `issues/000831.gobra` | on | verified | D |
| `issues/000991-1.gobra` | extended, experimental | `assert_error:assertion_error` at 11 | D |

### Proposal

| # | To | Request |
|---|---|---|
| 16 | `integrator`, `frontend` | **Group A, 4 files, typing only.** `readFrom` in `cmd/goproof-native/package.go` accepts `--hyperMode on/extended/off/noMajor` and `--enableExperimentalHyperFeatures`, lists them in `from_file`, and hands them to the loader. `form:rel` gets the typing rule above. `rel-fail01` has no option and needs the rule only. **In the same commit**: without a type error, a file with a mode other than `off`, or with `low`, `lowContext` or `rel`, stays undecided. Ignoring the option would be a false proof, because of the asserted conditions |
| 17 | `integrator` | **Group B, 2 files, no product.** Two equal runs are a state of the product. There `low(e)` is true and `rel(e, i)` is `e`, so a counterexample of the ordinary program under that reading is one of the product, in both modes. It may refute and **never prove**. `000991-2` then needs only that and a fresh `uint64`; `declassify-simple1` also what r17 and r30 of `KEYS.md` name |
| 18 | `integrator` | **Group C, 2 files, 3 with the second rule, no product.** Read each `low(e)` as a new unknown truth value each time it is evaluated, also in the body of a predicate. What is proved so holds for any two runs. It may prove and **never refute**, and in mode `on` only a function without `if`, `switch` or loop. In the two files `low` is only assumed. Second rule: two `low` of the same term share the unknown; `000850` needs it (`low(x) == low(res)` with `res` being `x`). The same *term*, not terms that are equal on a path: those may differ in the other run |
| 19 | nobody yet | **Group D, 8 files**: they prove `low` or an order between runs, or refute with two runs that differ. That needs a product or two copies of each path. I would leave them undecided |

First 16: it is small, and its refusal is needed before any of these options may be accepted. 17 and 18 must not be mixed:
`low` as true would prove `ensures low(res)` of any function, and `low` as an unknown would refute the files that verify.

Not among the 17, but refused for the same option: `issues/000878.gobra` and `issues/000881.gobra` (mode `on`, neither `low` nor `rel`, no branch,
verified). Under 18 they are ordinary files; they also wait for closures and for `package`. `rel-fail03.gobra` expects a parser error, has no
option, and is in `FIRST_RUN.txt` already.
