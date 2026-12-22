# Control flow inside a package: pinned

The package lane could not lower a function with an `if`, a loop, a label,
`break` or `continue`. The executor it shares with the jump lane already
decides all of those for one file; this slice lets a package function use them
around the package constants and calls the lane already had. Nothing in the
executor changes.

## What is pinned, and why these files

A read-only survey of every file the package command left undecided at
`3be3e69` found 27 whose only obstacle was a control-flow statement. Of those:

- **19 are already pinned** in `../parity-loops` (the raw jump lane's own
  matrix, expectations from upstream annotations). They are replayed here
  **through the package lane**, as a one-file package, and must decide exactly
  as the loops matrix says: same verdict, same sites, same Gobra error ids.
  `manifest.json` lists them as `cross_lane`.
- **2 were protected by no suite**: `loops-continue1.gobra` and
  `loops-continue4.gobra`, both verified upstream. They are pinned here
  byte for byte.
- **6 are not claimed**: `while1.gobra` (twice), `total-correctness.gobra` and
  `tour/Test2.gobra` (twice). Even the raw lane leaves them undecided (a
  product of two variables in an invariant, an unsupported statement). They
  stay undecided under the package command; no file was changed to make them
  pass.

## The generated oracle

`oracle/control_oracle.py` generates 75 programs with an `if`, a loop with a
literal bound, `break` or `continue`, around a package constant from another
file and a package call with a contract. Each has a single-file twin. The
oracle decides each program exactly by executing it: over this family every
branch compares `x` plus a constant with a literal, so the arguments split at
finitely many points and the truth between them cannot change. It shares no
code with the verifier. `decisions.json` is its verdict for every program, used
only with a matching receipt (`RECEIPTS.md`; there is none yet);
`programs.json` is the input. Two generations from the default seed are
byte-identical.

## Rules the package command is held to

- A loop without invariants and without a measure is decided by enumerating
  every path through it, as the jump lane does; past its step or point limit
  the function is `undecided`, never proved.
- A loop with invariants is checked as Gobra checks it: established on entry,
  preserved by one iteration from any state the invariants allow, and what
  follows is checked from any such state in which the condition is false. A
  refutation inside or after such a loop starts from such a state; it need not
  be reachable by an execution.
- `break`, `continue` and labels mean what Go says. `break` outside a loop, a
  `continue` outside a loop, a label that names no enclosing loop, and a label
  declared twice are type errors, at the same sites as upstream annotates them.
- A package constant, a call and its call-site precondition work inside a loop
  body and inside an invariant, as they do outside one.
- A callee is still proved before its caller, and a caller of a refuted or
  undecided callee is still undecided, exactly as in `../README.md`.

## Boundaries

- `while1.gobra` needs `i * y` in an invariant: non-linear, undecided.
- `multi-assign.gobra` needs an assignment of another shape: not control flow,
  undecided.
- Invariants with `old`, ghost variables, measures over several variables and
  loops over sequences are outside this slice.
