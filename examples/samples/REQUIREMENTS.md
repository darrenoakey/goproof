# Requirements for the sample packages

- **C1.** `Clamp(v, lo, hi)` with `lo <= hi` returns a value in `[lo, hi]`:
  `v` itself when it is in range, `lo` below the range, `hi` above it.
- **Q1.** `Remaining(limit)` with `0 <= limit` returns how many units are left
  under `limit`, never negative and never more than `limit`.
- **G1.** `Max(a, b)` returns the larger of two values.
