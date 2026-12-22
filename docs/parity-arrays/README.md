# Array updates and ownership: pinned upstream matrix

Six unmodified CC0 Gobra v26.09 files (commit
`d2c5af5450540c502855e53f4a5af1ba7630c41f`). The manifest pins every byte,
flags and expectation; the original frozen and expanded matrices are not
edited. The pairing is deliberate:

| Pinned file | What it checks |
|---|---|
| `array-index-simple4` | by-value updates, array returned from a call, nested by-value copy |
| `array-index-simple3` | by-value updates, call-by-value isolation, array equality |
| `array-index-simple8` | reads of a nested by-value and shared inner array |
| `array-index-fail5` | constant out-of-range index (`a[4]` on `[4]int`) must fail |
| `array-ownership-simple1` | `var a@` / `share a` grant per-cell `acc`; a fresh shared result can be written and has the recorded value postcondition |
| `array-ownership-fail1` | plain by-value local does **not** own `acc(&a[2])`: must fail with the annotated type error |

The `fail1` row is required to stay a failure: ownership may not be granted
by rewriting the program or its obligations. Positive expectations are the
upstream regression convention; negative expectations are the original
`ExpectedOutput` annotations (line after the annotation, no column pinned).

```sh
./scripts/check-native-development.sh --arrays
```

Unknown and unsupported are non-matches. `gobra`'s `@` shared-marker syntax
and `acc(&a[i])` pointwise footprint are in scope for this suite; sequence
conversion (`seq`), ghost declarations, nested pointer arrays and slice
literals are not part of these six rows unless a row itself needs them.

## Current native result

All 6 rows match. That is this suite only, not full Gobra parity.
`cmd/goproof-parity/arrays_test.go` pins which functions carry each row, and
`internal/nativegobra/raw_array_local_test.go` checks that small falsifications
of the unchanged sources are never proved.

`array-ownership-fail1` matches by its diagnostic: exactly one type error, on
line 9. The manifest files that annotation under `verification-failure`; the
comparison goes by the pinned diagnostic kinds and still needs every site.

The array lane follows these rules, taken from Gobra's desugaring at
the pinned commit:

- A clause belongs only to the declaration directly after it.
- Contracts read the input parameters. Stores in the body change local copies.
- A call's `ensures` holds only after that call, and only if the callee is
  itself proved. A callee's internal `assert` is never visible to a caller.
- A failure that depends on an abstract call result is `unknown`.
- `x@` and a leading `share x` make a body variable shared. Parameters and
  results stay exclusive in contracts.
- Taking the address of an exclusive value is a type error at that value.
- Reading a shared array copies it. Writes to a copy never reach the original.
- A function always holds full permission to its own shared variables, because
  nothing it can do in this subset gives permission away. `acc(&x)` therefore
  fails only when one assertion demands a cell more than once.

Refused as unsupported: fractional and wildcard permissions, `acc` anywhere but
a top-level conjunct, symbolic indices with sharing, slices, closures, `inhale`,
`exhale`, `assume`, and `--overflow` with sharing.
