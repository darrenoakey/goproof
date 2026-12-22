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
