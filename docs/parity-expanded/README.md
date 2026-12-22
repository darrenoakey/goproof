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

Four expanded rows remain unsupported. The smallest next gate is the
original `array-index-fail7.gobra`: a symbolic read of a fixed array literal
under `4 < i` should produce its annotated assignment/index diagnostic.
The positive initializer and invariant-search variants additionally require
array updates, quantified initialized ranges, and effectful exits. These
remain visible as unmatched, not approximations of the Boolean loop rule.
