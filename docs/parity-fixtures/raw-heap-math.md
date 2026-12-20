# Default raw Gobra integer heap versus checked Go arithmetic

The previous refusal at `defer-simple-01.gobra:8:9` was the native mode
boundary on `add(x *int, n int)`, not an upstream error. The ordinary
obligation is to own the cell, compute `*x += n`, retain `acc(x)`, and
show `*x == old(*x) + n` against the callee's entry heap. The pinned fixture
has **no `--overflow` flag**.

Pinned Gobra v26.09 source:

- [Config] defaults overflow checking to false.
- [IntEncoding] maps an exclusive integer value to Viper `Int` and a shared
  location to `Ref`, and uses Viper arithmetic on the values.
- [LeafTypeEncoding] reads/writes the field of a shared location and uses a
  field access predicate for permission, distinct from its value.
- [OverflowChecksTransform] emits bounds checks on executable bounded
  integer expressions, not on purely logical assertions. With it enabled,
  pointer reads and locals can be treated as within their machine types
  when checking expression range. `UnboundedInteger` is a separate source
  kind in [TypeBounds]. The new path does not add Ghost syntax or accept
  source-level `integer` cells.

For the restricted unchecked raw heap, initial integer cells and arguments
are mathematical integers, and supported arithmetic stays exact instead
of clipping or wrapping. Checked raw and ordinary Go paths still emit
executable overflow obligations. The existing independent exact linear
solver handles addition, subtraction and multiplication by a constant;
nonlinear symbolic multiplication remains `unknown`. It does not introduce
invented finite bounds on the mathematical heap. Countermodels are replayed
with exact values and labeled as mathematical heap models, not Go arguments.
Permission and alias checks are unchanged. Other unmodeled expressions,
Ghost source, and integer literals outside supported source typing still
fail closed.

Controls prove the `old + 1` postcondition across max signed 64-bit in raw
mathematical mode, reject a false inequality, and reject the same executable
increase in checked mode. An independent model control compares an entry
value greater than max signed 64-bit and reports it without truncation.
Conditional/deferred linear cases still verify in both applicable modes.

The original unchanged fixture now gets past the `8:9` mode guard. Its next
refusal is **`40:5`**, an explicit return followed by source in the same
block, which this heap lowerer does not yet model. No flag or fixture was
changed, and the nonlinear helper was not claimed as proved. Strict
compatibility remains 18/25, seven unsupported (exit 1).

[Config]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Config.scala
[IntEncoding]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/IntEncoding.scala
[LeafTypeEncoding]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/combinators/LeafTypeEncoding.scala
[OverflowChecksTransform]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/ast/internal/transform/OverflowChecksTransform.scala
[TypeBounds]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/util/TypeBounds.scala
