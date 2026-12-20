# Native scalar-cell heap slice

This package lowers a **checked Go function plus its Gobra annotations** to VCs; it does not run a solver or certify a proof. The caller must validate raw file directives and annotation markers, parse with comments, and type-check the full package before calling `Lower`. The caller must check that the assumptions are satisfiable before proving every goal; an inconsistent `requires` is not a proof. An unsupported construct is a lowering error, never a proof.

## Supported fragment

- One to three named homogeneous `*bool`, `*int`, or `*int64` formals; void or one named `bool` result. Integer cells support up to three matching scalar parameters. Body syntax includes stores, restricted leaf calls, bounded `if` paths without initializers, and explicit returns (an explicit value for a named result). Permission state and defers are independent across paths. Conditional Boolean postconditions are supported; conditional resource assertions are refused.
- Boolean literals, `!`, `&&`, `||`, `==`, `!=`, current `*p`, and pointer-formal equality or disequality including `nil`. Boolean operators preserve short-circuit evaluation. A result name is available only in `ensures`.
- `requires` and `ensures` with top-level conjunctions. `acc(p)` represents full ownership, `acc(p, n/d)` accepts bounded positive decimal literals with `n <= d` (up to nine digits each). No zero, wildcard, symbolic, nested/conditional or quantified resources. Current contract reads need an earlier `acc` on the same formal in that contract. Postcondition `old(*p)` uses the pre-state and needs an earlier `requires acc` on the same formal, independent of guards on the result. This deliberately rejects some valid contracts using alias-based or conditional framing.
- No pointer reassignment, address-of, allocation, other cell types, local variables, calls, branches, loops, annotations in bodies, globals or implicit frame effects. Unsupported signatures or expression shapes are refused. Document/comment and statement counts, contract lengths and expression nesting are bounded.

## Accounting and witnesses

The layouts are the set partitions of the formals and a distinguished `nil` value, with stable canonical class numbers, at most 15 layouts. Class 0 is `nil`. Every non-nil class starts with an unconstrained Boolean snapshot. This covers every possible equality/alias pattern without modeling numeric pointer addresses. Positive entry permissions exclude `nil`; permissions for all formals referring to a class are **summed once per class** with exact rational arithmetic, and entry layouts with more than full permission on any class are infeasible. Pure preconditions further restrict the layouts/values. A load needs non-null and positive owned permission; a store needs non-null and full owned permission. A store changes the shared current value for all aliased formals and changes no other class or entry snapshot. Since the body cannot transfer permissions, the caller-visible shares owed by postconditions are accumulated for each class against the unchanged owned share; repeated/aliased `acc` cannot double spend. Current postcondition reads see the exit value, not a new value created by returning permission.

Each input is synthetic: `$heap-layout` is the abstract layout index, and `$heap-entry-i` is the typed entry value of class `i` (irrelevant if unused in the selected layout). `Function.Pointers` and `Function.Layouts` decode those witnesses. They are **not** Go address values or ordinary scalar-input replays. Legal
integer scalar bindings are listed separately alongside the heap.

Integer and permission-transfer rules, real controls and the pinned raw
fixture boundary are documented in [the compatibility notes](../../../docs/parity-fixtures/integer-heap.md).

## Pinned source trace (not parity)

- Gobra [`Desugar.scala`][desugar] (`accessibleD`) treats `acc(p)` on a pointer as access to the addressable dereference; [`PointerEncoding.scala`][ptr] and [`BoolEncoding.scala`][bool] distinguish reference identity from a Boolean value. [`LeafTypeEncoding.scala`][leaf] lowers shared scalar assignment, value access and permission access to Viper `FieldAssign`, `FieldAccess` and `FieldAccessPredicate`. [`PermissionEncoding.scala`][perm] encodes fractions as Viper `FractionalPerm`, not integer division. [`AssertionEncoding.scala`][old] lowers `old` to Viper `Old`.
- Silicon [`ResourceDescriptions.scala`][resources] gives field resources positive-permission-implies-non-null and upper-bound properties. [`StateConsolidator.scala`][consolidate] combines snapshots and permissions for equal resource locations; [`ChunkSupporter.scala`][chunks] checks a positive share for a lookup; [`HeapSupporter.scala`][heap] consumes `FullPerm` and installs the new snapshot for a non-quantified field assignment. [`MethodSupporter.scala`][method] produces preconditions, records their heap, checks postcondition well-formedness and consumes the postconditions after execution. [`Evaluator.scala`][eval] evaluates `Old` with the saved heap. The local rules model only the restricted fragment above, not Silicon’s symbolic search, wildcard permissions, functions, predicates, quantified heaps, or backend behavior.

The source trace refers to Gobra `d2c5af5450540c502855e53f4a5af1ba7630c41f` and Silicon `6b540aa45e5af214f4727b7be463ce84b328fabd`. No upstream source or fixtures were copied, and no reference backend was run. `testdata/flags.go` is original; the tests type-check it with Go and use the repository’s native bit-vector solver to discharge or falsify the emitted VCs.

[desugar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala
[ptr]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/PointerEncoding.scala
[bool]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/BoolEncoding.scala
[leaf]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/combinators/LeafTypeEncoding.scala
[perm]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/PermissionEncoding.scala
[old]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/typeless/AssertionEncoding.scala
[resources]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/resources/ResourceDescriptions.scala
[consolidate]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/rules/StateConsolidator.scala
[chunks]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/rules/ChunkSupporter.scala
[heap]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/rules/HeapSupporter.scala
[method]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/supporters/MethodSupporter.scala
[eval]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/rules/Evaluator.scala
