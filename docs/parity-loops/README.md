# Jumps in integer loops: pinned before any support

Nineteen unmodified Gobra v26.09 files (commit
`d2c5af5450540c502855e53f4a5af1ba7630c41f`). **None is supported yet.** The
files, their expected outcomes and the oracle were fixed first. No verifier code
or test runs this corpus so far.

| Expected | Files |
|---|---|
| verified (9) | `continue2`, `continue3`, `continue5`, `continue-label1` to `continue-label5`, `break-label1` |
| one failed assertion or invariant (5) | `continue-fail2`, `continue-fail3`, `continue-fail4`, `break-label-fail2`, `continue-label-fail2` |
| type error (5) | `break-fail1`, `continue-fail1`, `break-label-fail1`, `continue-label-fail1`, `duplicate-labels` |

`loops-break-label2` is left out: it also needs nested arrays and ghost variables.

## Rules to implement

Read from Gobra's desugaring at the pinned commit and Viper's control flow graph.

- The invariants hold on entry. Then every variable that *reachable* code of the
  loop assigns is forgotten, and only the invariants are known.
- `continue` runs the post statement, and then the invariants must hold.
- `break` leaves with the state it has. The invariants are not checked, and the
  loop condition is not known to be false.
- A label names an outer loop; the inner loop is left without its invariants.
- Code after a jump never runs, and what it assigns is not forgotten.
- `/` truncates towards zero, and `%` takes the sign of the left operand.

Open question: whether a variable that is assigned only on a path out of a loop
is forgotten. Viper's sources did not settle it. The oracle uses no program whose
outcome depends on it, and an implementation should refuse or forget.

Five files have `decreases` measures. The oracle ignores them. Matching those
files needs a termination check, or a stated reason why none is needed; it must
not be dropped in silence.

## Oracle

`oracle/loop_oracle.py` shares no code with the verifier. It parses the text
itself and runs it over sets of concrete states.

- `check reference` agrees with 18 of the 19 files. `duplicate-labels` is outside
  it. For some verified files it only searched, because their integers are not
  bounded; it prints which.
- `oracle/loop_oracle.json` has 245 generated programs: 100 verified and 145 that
  fail. Each verified one is bounded, so it was decided and not just searched.
  Each failing one lists every point that can fail first. A verifier must report
  one of those, and nothing else.
- The programs were also translated to Go and run. No run broke an assertion the
  oracle calls verified. One verified program never ends for one input, which its
  contract allows: without `decreases`, only partial correctness is claimed.
