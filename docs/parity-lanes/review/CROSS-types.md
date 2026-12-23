# Cross review by the types lane

From reading only: nothing was compiled or run, so each result below is a prediction.
`U:` is `src/main/scala/viper/gobra/` of Gobra v26.09 (`d2c5af5`), `F` is `internal/nativegobra/front`.

| | Severity | Where | State |
|---|---|---|---|
| K1 | medium for the test, none for a verdict | front end, `own/choices.gobra:44` | open |

## Front end `d29bcc0..2de1b6b`

Read: `68ae58d`, `927db6b`, `4b64ac7`, `1250728`, `2de1b6b`, and their controls `25de400`, `ad6603f`, `f91d520`; with what they
call in `raw_fe_lower.go`, `raw_fe_nil.go`, `raw_heap_slice.go` and `raw_abs_value.go` at `2de1b6b`. Not judged: `d29bcc0` itself, with S5, and E1.

### Slices, `===` and `!==`

**It is equality of the whole value, as upstream.** `PGhostEquals` becomes `GhostEqCmp` (`U:frontend/Desugar.scala:2754`), and slices have no `equal` of their own, so it is
`==` of two terms of the domain `Slice[T]` (`U:translator/encodings/combinators/TypeEncoding.scala:197`). The axioms `slice_constructor_over_deconstructor` and
`slice_deconstructor_over_constructor` (`SlicesImpl.scala`) make that the same as equal array, offset, length and capacity. The elements do not count.
Native compares `heapSlice.t`. `heapSliceOf` states the first axiom for its term and `heapSliceMade` the second, under the same condition on the bounds.

| Asked | Upstream | Here |
|---|---|---|
| the nil slice | `smake(defaultArray, 0, 0, 0)`, the array of length 1 (`SliceEncoding.scala`, `nilSlice`; `SharedArrayComponentImpl.scala`, `arrayNil`) | `heapNilSlice`, the same, with `heapAlen(nil) == 1` |
| `s == nil`, `s[:] !== a[:]` for a shared `a [0]int` (`issues/000362:17`) | the arrays have the lengths 1 and 0 | the same: `heapArrayFacts` gives 0 for `a`, which is not nil |
| ghost slices | one encoding for both kinds (`Desugar.scala:4001`) | one value, `heapSlice`. `[]T === ghost []T` is a type error on both sides |
| other element types | `[]int === []int64` is a type error (`ghostComparableTypes`), so no comparison of two sorts exists | the same, `feGhostComparable`. One sort for all, but an `Eq` of slices is only built for operands of one type; `oneOf` also compares the sorts of the elements |
| one sort for all element types | Gobra has one for the basic types as well: an element is shared, so `Slice[Ref]`. Structs and arrays have their own | a quantifier over slices could see the difference; it is refused, since it closes a fact about the length of an array (F41) |
| `s === i`, `i` an interface | boxes `s` | refused |
| `s === nil` | not followed | refused: `nilTypes` has no case for `===`. No upstream file has it |

### The rest of the range

- **Bit operations.** One function for each, also of literals, and only a declared constant is computed (`Desugar.scala:559-568`, `IntEncoding.scala:87-198`). The count of a shift is asked to be at least 0,
  with `shift_precondition_error` alone, wherever the shift stands: upstream translates the failure at the application itself (`handleShift`). It keeps that id inside the condition of `:|` too, on both sides.
- **`x op= e`** is `x = x op e` (`Desugar.scala:1735-1753`), evaluated twice; no operand has an effect there, since the rewriting has lifted the calls. An index that is out of range fails twice at one place with one id.
- **`c ? a : b`** is `CondExp`: each side is asked for its value under its own condition. `Ite` is built only for two values of one form and one sort. A struct or an array as a value has a term but no case in `oneOf`, and is refused.
- **`old(e)`** changes the stores and not the variables, as `vpr.Old` does. A parameter that was assigned to is refused (`changed`), also for values that are terms.
- **S1.** `feMadeOf` stops where `absHead` gives no parts, and `absComparableType` asks for its `ok`. The other walks over types (`thPlain`, `collSort`, `tyLeaves`, `feComparableType`) stop at a struct or
  at a mathematical type, and `thLosesType` of the merged tree stops at a struct. So `Marked` and `Chain` of the controls end. The three new refusals are found in either order of the declarations.
- **The 12 pinned files** are the upstream ones, byte for byte, and `manifest_verdicts.json` has their annotations (checked by a script).

### K1. The control has a type error, so it measures nothing

`docs/parity-lanes/frontend/own/choices.gobra:44`:

```gobra
	r = c ? p : nil
```

`typeMerge` has no case for `nil` (`U:frontend/info/implementation/property/TypeMerging.scala:18-56`; "currently, only merging of l and r being identical types is supported"), and neither has
`feMergeType`. So Gobra says "not mergeable" here, and native does too: `LoadGobraPackage` returns a type error, `callVerdicts` ends with it, and
none of the ten verdicts of `TestSharedChoices` is looked at. The typing is right and the control is wrong. Fix: drop lines 44 and 45, or use a variable of type `*List` that is nil.
`LOWERING.md` ("or be `nil`") and the case `"?:"` of `nilTypes` describe the same thing, which cannot occur.

**CLEARED at `2de1b6b`**, for `d29bcc0..2de1b6b`. I found no false proof and no false error. K1 should be fixed before the first run.
