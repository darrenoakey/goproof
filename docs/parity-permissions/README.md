# Fractional permissions and shared indices: pinned upstream matrix

Fourteen unmodified Gobra v26.09 files (commit
`d2c5af5450540c502855e53f4a5af1ba7630c41f`). They were chosen and pinned before
any verifier change for them. The manifest pins every byte. Expected
diagnostics are copied from the upstream `ExpectedOutput` annotations: the kind
as written, on the line after the annotation.

| Pinned file | What it checks |
|---|---|
| `fields-simple1` | a caller keeps half and so keeps the value across a call |
| `fields-simple2`, `fields-simple3` | amounts built from named constants |
| `fields-fail1` | halves and quarters given away until none is left |
| `fields-fail2` | Boolean operands in an amount are type errors |
| `fields-fail3` | division by zero makes a contract ill-formed |
| `fields-wildcard-fail1` | a wildcard permission never allows a write |
| `perm-simple1`, `perm-fail1` | `perm` parameters, variables and arithmetic |
| `structs-simple3` | permission through an alias `p := &y`, then a false claim |
| `tutorial-permissions` | method calls framed by `old` |
| `shared-index-simple` | a loop writes `s[i]` through a slice of a shared array |
| `shared-index-impl-error` | the same loop runs one index too far |
| `shared-index-spec-error` | an invariant reads one cell too far |

```sh
goproof-parity -permissions
```

Unknown and unsupported are non-matches.

## Current native result

7 of 14 rows match: every `fields-*` row. The other seven are refused as
unsupported. `cmd/goproof-parity/permissions_test.go` pins this inventory.

- An amount is `_` or a constant `n/d`, above zero and at most one. Operands are
  integer constants, literals, `+`, `-` and `*`.
- A caller knows a value after a call only if it kept some permission. Getting
  permission back does not restore the value.
- `_` takes an unknown part and leaves an unknown part. What is left allows
  reads, never a write or a fraction.
- Demands are taken in source order, for each possible aliasing of the pointers.
- A caller that fails by its callees' contracts is reported even when a callee
  fails too, as in Gobra. It is proved only if every callee is.
- Division by zero is reported only in the first `requires` conjunct.

`fields-wildcard-fail1` matches with `main` reported as `unknown`: its own
obligations hold under the contract of `test`, and `test` is refuted.

Type errors in a contract are located at the clause, so only the line is exact.
