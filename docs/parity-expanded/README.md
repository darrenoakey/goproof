# Expanded ordinary-functional upstream replay

This separately pinned corpus uses unmodified CC0 Gobra v26.09 files from
commit `d2c5af5450540c502855e53f4a5af1ba7630c41f`. It does not replace or
modify the original 25 rows. The manifest pins all file bytes, flags and
expectations. Positive expectations come from the upstream regression
convention (no expected failure annotations); negative expectations come
from the original annotations, with exact next-line sites where the
reference does not specify a column. No upstream JVM run is claimed.

The pairs cover a reachable failure after `break` versus an unreachable
assertion after `continue`, symbolic array indexing with an out-of-range
input versus a verified array-initialization invariant, and quantified
loop invariants in a first-match search with safe and unsafe early exits.
Unsupported and unknown are non-matches.

```sh
./scripts/check-native-development.sh --expanded
```

## Measured early-exit increment

The comparison point is `548cc1a`: only the pinned expanded corpus and its
harness were added to the `d0960bc` verifier. It matched 25/25 frozen rows
(exit 0) and 0/6 expanded rows (exit 1). The frozen JSON was byte-identical
to the retained `d0960bc` receipt.

The first discrepancy was `loops-break1.gobra` (raw scalar `for` refused at
`7:2`). The native verifier now models a stable Boolean condition and a body
consisting only of one unlabeled `break` or `continue`, without an initializer
or post statement. On a `break`, the unchanged continuation is reachable;
on a `continue`, only paths where the guard is false can reach it. The
continuation is still fully lowered and its real assertion is checked. The
paired originals now match: `break1` reaches the assertion at `11:2`, and
`continue1` verifies because it cannot reach that assertion. The witness
is not inferred from how the fixture was named. Independent mutable-body,
label and unresolved-symbol refusals remain, and a symbolic guard can
produce an actual input counterexample.

## Measured symbolic-read increment

The fixed-array baseline is `baf75a0`: 25/25 frozen (exit 0) and 2/6 expanded
(exit 1). The native mathematical mode now checks symbolic reads of an input
array or fully supplied positional fixed `int` literal. The size cap is eight
*cells*, not a bound on integer values. Each cell is independent; an exact
selection over the indexed cell is guarded by separate lower- and upper-bound
obligations. The selector and any counterexample use mathematical integers,
not Go wrapped results. Checked ordinary array behavior stays separate.

Gobra v26.09 [ArrayEncoding](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/arrays/ArrayEncoding.scala#L152-L156)
uses the exclusive array component for an ordinary indexed array value.
In `array-index-fail7.gobra`, the unchanged assignment upper-bound oracle
matches at `9:7` with exact mathematical index `i=5`. Independent valid reads
prove the selected literal cell and correctly guarded input-array accesses;
wrong cells, negative indices, and upper-bound failures are detected.
Short-circuited, unreachable reads contribute guarded obligations, not
unconditional errors. Mutations, slices, effects and unresolved proofs are
not accepted by this read-only rule.

## Measured initializer increment

The unchanged `array-index-simple7.gobra` now verifies both `clear` bodies.
The supported shape is a fresh named fixed `int` array result (up to 1024
cells), initialized by one increasing, unit-step loop with a pure scalar
store. The frontend verifies the precise bound, initialized-prefix
invariant and quantified postcondition; malformed or nonmatching clauses
are not assumed or replaced with the stored value. Named-result fallthrough
is the normal return in this admitted Gobra form. A temporary bare return
is used only for `go/types` and removed before proof lowering.

The proof uses an arbitrary cell index, not enumeration or a bounded range
of possible contents. It checks prefix establishment and preservation for
both the written cell and every untouched cell, index bounds, and the exit
postcondition. The `share` form requires the full pointwise `acc(&a[k])`
footprint of the fresh result; the accepted single store preserves that
footprint, with no transfers or pointer escapes. Each goal is queried
independently through the existing exact linear solver. This represents the
initializer's universal obligations without a 64-cell simultaneous model.
Independent 17-cell controls prove shared and exclusive fills, refuse absent
or partial footprint and nonunit/effectful updates, and reject a wrong
store or postcondition as a non-proof.

The expanded corpus remains incomplete: `loops-break2.gobra` and
`loops-break-fail2.gobra` require a second, effectful loop with existential
search state and branch-dependent termination. Neither is covered by the
initializer or read-only rules. The frozen 25-case corpus is unchanged.
