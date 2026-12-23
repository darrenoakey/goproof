# Hand traces of the pinned files

For every pinned file with a `type_error` annotation: which rule reports, at
which node, and whether that node is on the annotated line. Read from the
sources and the handler files, by hand; nothing was compiled or run. The line
numbers are those of the upstream file. `E:` is `ExprTyping.scala`, `S:`
`StmtTyping.scala`, `T:` `TypeTyping.scala`, `P:` `Assignability.scala`.

A site is **mine** when a handler of this lane reports it, **core** when the
frontend's checker does, **other lane** when a construct of another lane is
what carries the error, and **open** when a rule upstream applies is not run by
anyone yet (see REQUESTS.md). The line is the node upstream places the message
on, read from its source.

## Arrays

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `array-type-fail1:8` | `func foo(a [-12]int)` | `type:array`, `array length should be positive, but got -12` at the length (`T:44`) | 8 | mine |
| `array-type-fail2:9` | `b = a` | `b` is `[42]int`, `a` `[12]int`: not assignable (`feAssignableAll`), at the statement (`S:72`) | 9 | core (`stmt` AssignStmt). The core reports "the values are not assignable to the variables" at `x.Pos()` — no: that is `short` (`:=`). For `=` the core types both sides and runs **no** assignability check (`raw_fe_walk.go:879-898`). **open**, REQUESTS §5 |
| `array-type-fail3:7` | `requires a == b` | `bin:==`, `[1]int` and `[2]int`: neither assignable to the other, "neither operand is assignable to the type of the other operand" at the start of the left operand (`E:491`) | 7 | mine |
| `array-type-fail5:10` | `var a [N]int` | `type:array`, `N` = −4, at `N` | 10 | mine |
| `array-literal-fail1:8` | `a := [1]int{false}` | `lit:array`, `false` not assignable to `int`, at the literal (`P:236`, `E:236`) | 8 | mine |
| `array-literal-fail3:8` | `a := [2]int{1, 2, 3}` | `lit:array`, unkeyed keys are `0,1,2`; `2 >= len 2`: "found out-of-bound keys" at the literal | 8 | mine |
| `array-literal-fail5:9` | `a := [n]bool { false, true }` | `type:array`, `n` is a parameter, not a constant: "expected constant array length" at the type | 9 | mine |
| `array-literal-fail8:8` | `assert [3]int{..} == [4]int{..}` | `bin:==`, different lengths, at the start of the left operand | 8 | mine |
| `array-literal-fail12:8` | `a := [2]int{1: 10, 20}` | `lit:array`, keys `1,1`: "found overlapping keys" at the literal | 8 | mine |
| `array-literal-fail13:8` | `a := [1]int{1: 42}` | `lit:array`, key `1 >= 1`: "found out-of-bound keys" | 8 | mine |
| `array-literal-fail14:8` | `a := [2]int{1: 42, 1: 24}` | `lit:array`, "found overlapping keys" | 8 | mine |
| `array-literal-fail15:10` | `a := [ONE]int{12, 24}` | `const ONE = 1`, so `[1]int{12, 24}`: key `1 >= 1`, "found out-of-bound keys" at the literal | 10 | mine, through `feConstInt` on `ONE` (frontend's constant) |
| `array-index-fail1:8` | `assert a[2]` | the index is in bounds; the assertion has type `int`, not an assertion: `assertion` reports at the expression (frontend) | 8 | core |
| `array-index-fail2:8` | `n := a[-2]` | `index:array`, constant `-2 < 0`: "index -2 is out of bounds" at the index (`E:373-374`) | 8 | mine |
| `array-index-fail3:8` | `n := a[2][0]` | inner `a[2]` is `int`; outer `[0]` on `int`: "int index is not a proper index of int" at the outer index (`E:427`) | 8 | mine |
| `array-index-fail4:8` | `n := ([4]int{1,2,3,4})[16]` | `index:array`, `16 >= 4` | 8 | mine |
| `array-literal-fail9:8` | `n := ([3]int{1,2,3})[5]` | `index:array`, `5 >= 3` | 8 | mine |
| `array-literal-fail10:8` | `([3]int{1,2,3})[1] = 42` | the left side is an element of a literal: `assignable` is false for an index of a non-addressable array (`P:145-147`: `PointerT(_: ArrayT)` no, `ArrayT` needs `assignable(b)`, a literal is not). Reported by `PAssignment` at... `assignable.errors(a)(a)`, at the left side (`S:71`) | 8 | **open**: the core runs no `assignable` check, REQUESTS §5 |
| `array-type-simple1`, `-simple2`, `array-index-simple3`, `-simple4`, `array-length-simple2` | — | no annotation; every construct is this lane's and must type | — | mine (positive) |

## Structs

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `issues/000043:7` | `type Wrong struct { w Wrong }` | "invalid recursive struct": `wellDefType` reports at the struct (`T:121`), `PTypeDecl` reports "invalid recursive type Wrong" at the declaration (`S:47-48`). Two rules, one line | 7 | core (`structs`, `cyclic`) |
| `issues/000043:13` | `w struct { w Wrong2 }` | the inner struct is recursive through its name: at the inner struct | 13 | core |
| `issues/000043:19`, `:24` | `Wrong3 { w Wrong4 }`, `Wrong4 { w Wrong3 }` | a cycle of two names: each declaration reports | 19, 24 | core |
| `issues/000043:39`, `:44` | `Wrong7`, `Wrong8 { w Wrong8 }` | the same | 39, 44 | core |
| `global-const-2:11` | `const Answer = cell{42}` | a global constant: `wellDefConstSpec` (`MemberTyping.scala:97-113`), not the statement rule. The value is assignable to `cell`, so the assignability check is silent, and `wellDefIfConstExpr` runs on it: its type is a struct, the last case, "expected a constant expression, but got cell{42} instead" at the expression (`ExprTyping.scala:1168`). The literal is well-formed, so no rule of this lane speaks. | 11 | core (constants) |
| `issues/000249:18` | `a = b` | `a` is `*cell`, `b` `*pair`: not assignable (`feSame` of the elements fails), at the statement | 18 | **open**, REQUESTS §5 |
| `000021`, `000028`, `structs-simple4`, `000042-1`, `structs-simple5`, `literals`, `literals2` | — | no `type_error` annotation (`literals:21` is a failing assertion) | — | mine (positive) |

## Pointers

`issues/000016` and `zero_sized_equality/equality` have no `type_error`
annotation. `000016:12` `(*c).val` goes through `un:*` then `sel`: both mine.

## Sized integers

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `int-bounds1:8` | `var x int8 = 200000` | `PIntLit => numExprWithinTypeBounds` (`E:225`): the literal's type is the untyped integer, the context `int8`; `assignableWithinBounds` fails: "constant expression 200000 overflows int8" at the literal | 8 | core (`literal`, context) — REQUESTS §6 |
| `int-bounds1:14` | `y -= 32768` | `PAssignmentWithOp`: the right side `32768` with context `int16` (the left's type) overflows, at the literal (`S:83`) | 14 | core — REQUESTS §6 |
| `int-bounds1:19` | `u = -1` | `u` is `uint`; `-1` is untyped, context `uint`, `intValInBounds(-1, uint)` fails, at `-1` | 19 | core — REQUESTS §6 |
| `000133-2:11` | `var y IntType = x` | `x` is `int`, `y` `IntType` (a defined type): not assignable, one is defined and not identical (`P:118-119` needs one not defined); `variables` reports at `x.Pos()` of the **spec** (`raw_fe_walk.go:993`) = the `var` keyword's line | 11 | core (`variables`) |
| `000128-2:9` | `return int64(i) + int(1)` | the function's result is `int64`; `int(1)` is `int`; `int64 + int` not mergeable: `mergeableTypes` "int64 is not mergeable with int" at the operator (`E:515`) | 9 | core (`bin:+`) |
| `000128-2:37` | `snd = T2(fst)` | `T2(fst)` with `fst: T3`: `convertibleTo` fails (underlying types differ in field names), "T3 is not convertible to T2" at the call (`Convertibility.scala:18-20`, `E:268`) | 37 | mine (`call:conversion`) |
| `000128-2:46` | `var snd T4 = T4(fst)` | the same, `T1` to `T4` (fields in another order) | 46 | mine |
| `000128-2:54`, `:64` | `var snd = T4(fst)`, `snd := T4(fst)` | the same | 54, 64 | mine |
| `000128-2:57`, `:67` | `assert snd.x == 1` | `snd` got no type (the conversion was invalid): `snd.x` is skipped as a child is invalid... upstream reports because `snd` is `UnknownType` and `x` is not a member: at `x` (`E:98`) | 57, 67 | core (a use of an invalid value; `typeOperand` returns the child's `feInvalid` and the parent is skipped) — **the second site needs upstream's behaviour on an invalid value**, see below |

**`000128-2` second sites.** Upstream's `createWellDef` runs a node's rule only
when all children are well-defined. `snd` after a failed conversion is
`UnknownType`; `isExpr(snd)`... is `snd` well-defined? A `PNamedOperand` whose
declaration had an error: upstream's `wellDefID` on the use reports nothing
(the error is on the declaration), and `exprType` gives `UnknownType`. So
`wellDefExprAndType(PDot)` runs, `resolve` finds no member, and `E:98` reports
at the selector. In the frontend's walk, `c.typeOf(snd)` would be `feInvalid`
(the declared type of a failed `declare` is `feInvalid`), and `typeOperand`
returns the child's `feInvalid` without a report. So the line 57 would have no
message and the annotation is unused: a **disagreement** unless the core
reports a member of an invalid value. This is recorded for the frontend
(REQUESTS.md §8).

## Index and slice

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `slice-init-fail1:10` | `s := a[:]` with `var a [4]int` | `PSliceExp`: `arraySliceBounds` pass; `!addressable(a)`: `a` has no `@`, so it is Exclusive, not Shared; "array a is not addressable" at `a` (`E:453`) | 10 | mine (`slice`, kind `array`). `tyAddressable` now follows `c.shared` |
| `string-slice-fail0:8` | `x := "hello"[0:100]` | length 5; `high = 100 > 5`: "index 100 is out of bounds" at the high bound (`E:722`) | 8 | mine |
| `string-slice-fail0:10` | `y := "hello"[-1:100]` | `low = -1`: at the low bound | 10 | mine |
| `string-slice-fail0:12` | `w := "world"[2:0]` | both within bounds, `2 > 0`: "invalid slice indices: low > high" at the expression (`E:726-727`) | 12 | mine |
| `string-slice-fail0:14` | `z := "world"[0:2:-1]` | a string takes no third index: the pattern `(StringT, .., None)` fails; "invalid slice with base string and indexes ..." at the expression (`E:472`) | 14 | mine |

## len and cap

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `slice-length-fail1:8` | `n := len(nil)` | `underlyingType(NilType)` is `nil`, which prints `nil`: "expected an array, string, sequence or slice type, but got nil" at the argument (`E:596`) | 8 | mine (`call:len`, kind `nil`) |
| `slice-cap-fail1:8` | `n := cap(nil)` | "expected an array or slice type, but got nil" at the argument (`E:607`) | 8 | mine (`call:cap`, kind `nil`) |
| `seq-length-fail1:8` | `requires 0 < len(n)` with `n int` | the same `len` message at `n` | 8 | mine (`call:len`, kind `int`); the handler's fallback |

## What the traces changed

- An unknown struct key is reported at the key, not at the literal (`IdTyping.scala:23`
  through `NameResolution.scala:373-380`); two earlier rows and REQUESTS §2, §9 said
  otherwise and are corrected. No pinned `type_error` site is a keyed literal.
- `tyAddressable` accepted every variable. Upstream's `addressable` is Gobra's
  Shared (a name declared with `@`), not Go's; `slice-init-fail1` depends on
  it. Now `c.shared`, with a composite literal as the one addition
  (`effAddressable`, `P:20-23`).
- The message of `&x` is the binary property's, "got X that is not effective
  addressable", at `x`.
- Five sites are **open**: an assignment's right side is not checked for `=` by
  the core (`array-type-fail2`, `000249`), a left side's assignability is not
  checked (`array-literal-fail10`), and three constant bounds are the
  frontend's (`int-bounds1`). REQUESTS.md §5, §6.
- One likely disagreement: `000128-2:57` and `:67`. REQUESTS.md §8.

## acc for memory

The rule is `GhostExprTyping.scala:92-107`: the amount at the amount, the
operand at the whole `acc`. Of the seven annotated sites in the four pinned
files, my handler reports at two; the other five are reported by a child's rule
(an invalid division, an address that is not addressable), which skips `acc`,
as `createWellDef` skips a node with a child that is not well-defined.

| File: line | Code | Rule and node | Line | Who |
|---|---|---|---|---|
| `perm-fail2:8` | `acc(i, "test")` | `i` is `*int`, kind `pointer`; the amount `"test"` is a string, not assignable to `perm`: "expected perm or integer division expression, but got \"test\"" at the amount (`GhostExprTyping.scala:95`) | 8 | mine |
| `perm-fail2:14` | `acc(i, int8(1)/uint64(2))` | `int8` and `uint64` are not mergeable: the division's rule reports at the division; `acc` is skipped | 14 | core (`bin:/`) |
| `perm-fail2:20` | `acc(i, true)` | `bool` is not assignable to `perm`: at `true` | 20 | mine |
| `fields/fail2:11` | `acc(&x.val, true/2)` | `true/2`: the division reports at its operand; the operand `&x.val` is a pointer, well-formed | 11 | core (`bin:/`) |
| `fields/fail2:15` | `acc(&x.val, 1/true)` | the same, at `true` | 15 | core (`bin:/`) |
| `array-index-fail8:10` | `acc(&a[2])` | `a` has no `@`: `&a[2]` is not effectively addressable, "got a[2] that is not effective addressable" at `a[2]` (`Addressability.scala:20-23`); `acc` is skipped | 10 | mine (`un:&`) |
| `wildcard-perm:12` | `var x int :\| acc(p, _) && ..` | the wildcard is typed `perm` by the dispatcher and passes; the error is `:\|`'s (the condition is not pure), the core's | 12 | core (`:\|`) |

`acc(e)` has one operand in this parser; upstream's implicit `PFullPerm` has
type `PermissionT`, so no amount is checked in either.

## Second reading of the fixes (T37 to T40), traced through the final code

| Input | Path through the code | Line |
|---|---|---|
| `a[0]`, `a` a `[4]int` | `tyArrayLen`: kind `array`, returns `u.Len` = 4; `v.Cmp(4)`. (T37: the T12 rewrite had returned nil for an array itself, and this crashed.) | the index |
| `a[0:9]`, `a` a `[3]int` | `tySlice`: `length` = 3; `high` 9 is within neither bound: "index 9 is out of bounds" at `9` | the bound |
| `acc(&x.f)` in a `requires` | `tyAddress` asks `feSeparation.location(x.X)` and nothing about the context; `x.f` is an actual field, so `*int`. (T38: `c.within[x]` had refused every `&` in a contract, 147 files.) | no error |
| `maps-fail3.gobra:17`, `map[ActualStruct]int` in a signature | `Bodies` runs after the functions, so the map type is in `c.types`; `tyMapKey` → `tyGhostFields` sees the `ghost f` field: at the map type | 17 |
| `maps-fail1.gobra:15`, `map[map[int]int]string` in a body | the same pass; `feComparableType` of a map is false: at the map type | 15 |
| `maps-fail1.gobra:17`, `make(map[map[int]int]string)` | `tyMake`, at the type argument, as upstream from `PMake` (`ExprTyping.scala:631-632`); `tyResolve` also reports the map type on that line; `feCheckFile` keeps one per line (`raw_fe_check.go:190`) | 17, once |
| `S{A; B}`, `A{C; x}`, `B{D}`, `C{x}`, `D{x}` | `tyTwice`: `A`'s set is `C`, `x`(0) and then `C`'s `x` at 1 loses to it; `B`'s is `D`, `x`(1). Promoted into `S`: `x` at 1 and `x` at 2, not equal: no duplicate. (T40) | none |
| `E{v; A; B}`, `A{v}`, `B{v}` | the promoted sets are unioned among themselves first: `v` at 1 twice, a duplicate, which the union with `E`'s own `v` carries (`MemberResolution.scala:248-252`, then `:66`). (T10) | the struct |

`tyTwice` is `init` and `union` as `AdvancedMemberSet` has them, over the same
recursion as `pastPromotions`; checked by a mirror on seven shapes.

## Third reading (T40 for methods, T18, T19, T22, T45, T46)

| Input | Path through the code | Line |
|---|---|---|
| `S{A; B}`, `A{C}` with a method `m`, `B{D}`, `m` of `C` and of `D` | `tyTwice(A)` gives `m` of `C` at 1; `A`'s own `m` at 0 wins, and comes to `S` at 1. `m` of `D` comes to `S` at 2. Not equal: no duplicate (`MemberResolution.scala:251`) | none |
| `maps-fail3.gobra:17`, in a signature | types are known, so `tyMapType` itself runs `tyMapKey`: at the map type; the type is `feInvalid`, so uses of `m` are silent and `tyResolve` skips it | 17, once |
| `maps-fail1.gobra:15` and `:17`, in a body | the same; at `:17` the argument of `make` is invalid, so `tyMake` does not run | 15, 17, once each |
| `type M map[K]int` above `type K struct{ ghost f int }` | `tyKnown(K)` is false during `collect`; `tyResolve` reports it in `Bodies` | the map type |
| `map[string]int{x: 1, "": 2}` | `x` is no constant and is not remembered | none |
| `map[int]int{A: 1, B: 2}`, `A` and `B` equal constants | a bare name is a `PIdentifierKey`, which `constVal` leaves out (`Assignability.scala:332-335`) | none |
| `acc(s)`, `s` a ghost slice | a `GhostSliceT` is no `SliceT` (`Type.scala:164`): at the `acc` | the `acc` |

## Lowering of struct and array values (part 2)

Read from the final code, not run. Pinned in `PINS.json`, slice "struct and array values".

| File | Path through the code | Expected |
|---|---|---|
| `array-index-fail7:9` | `index:array`, no operand in memory. `i` against 4: `0 <= i` follows from `4 < i`; `i < 4` fails: `assignment_error:seq_index_exceeds_length_error` | agrees |
| `array-index-fail5:9` | zero of `[12]int` is a literal of zeros; element 4 is 0; `0 != 0` is false | agrees |
| `array-index-fail6:8` | the literal's element 1 is `false`, asserted | agrees |
| `array-length-fail1`, `fail2`, `array-capacity-fail1`, `fail2` | the length of the type, 12 == 21 and 21 == 12, both false | agrees |
| `array-literal-fail6:8` | `cap` is 2, compared with 4 | agrees |
| `array-literal-fail7:8` | two sequence literals; `Eq` is false in the solver | agrees |
| `array-index-simple3` | `test1(a)` binds the value, so the caller's `a` keeps 12; `a != b` from `a[1] != b[1]` | agrees |
| `array-index-simple4` | `r[0] = a` puts the one sequence of `a` in the one sequence of `r`; `b[0][1]` is the element of `SeqAt(b, 0)` | agrees |
| `array-literal-simple1` | nested literals are sequences of sequences; in `test10` the bounds of `i` are what `==>` has on its left | agrees |
| `array-length-simple2`, `array-capacity-simple2` | the constant `N` in the type | agrees |
| `array-type-simple1`, `simple5`, `structs-simple4` | parameters, zero values and one field | agrees |
| `array-convert-fail4`, `fail5`, `simple1`, `array-literal-simple3` | `form:to seq` on an array needs the hunk of REQUESTS 13 | undecided until then |
| `array-index-simple9`, not pinned | `test10` has `share res`; no lane has `stmt:share` | undecided |

Of the 21 pinned files 17 agree and 4 wait for the hunk. "Agrees" is what the reading gives; the solver's answer on these terms is not known.

Decisions that a reader of the code may ask about:

- `==` of arrays compares elements as `===` does (no `goEqual` in `ArrayEncoding`). With a ghost
  or blank field in the element that is not Go's `==`, so it is refused.
- An element without a key after one with a key has another index in Gobra than in Go
  (`Assignability.scala:347-354`): refused.
- The lengths of an arbitrary array are facts of the state. The quantifier takes from there what
  the type says of its variable; with `define`, `exists a [1]int` could take a longer sequence.

## T10 at the selection, and T12

| Input | Path through the code | Line |
|---|---|---|
| `x.m()`, `m` promoted from `A` and from `B` at one depth | `tyMember` gives the later one, so the call has no error of its own; `tyStructMembers` reports the struct | the struct only |
| `type A [3]int; var p *A`: `p[0]`, `p[:]`, `len(p)`, `cap(p)` | `tyArrayLen`: what `p` points to is a named type and no `ArrayT` (`ExprTyping.scala:380, 447, 591, 601`) | the index, the slice, the argument |
| `s[i:]`, `i` of `type T int`; `s[m[k]:]` | a bound has to be `IntT` as it is (`:437-454`) | the slice |
| `len(m[k])`, `cap(m[k])`, `m[k][:]`, `m` a `map[int][]int` | `tyWrapped`: `underlyingType` keeps the `Single` of a type without a name (`UnderlyingType.scala:28`) | the argument, the slice |
| `m[k][0]`, the same `m` | `tyIndex` goes through `feSingle`, as upstream matches `Single(base)` (`:375`) | none |

Still open from T12 and not this lane's: `[]uint8("abc")` (`raw_fe_types.go`, `feConvertible`).

## T52, T53 and T54

`own/pointers.gobra` was committed before the code of T54.

| Input | Path through the code | Result |
|---|---|---|
| `type S struct{ p *E; n int }`, `E` without fields: `y := x; assert x == y` | `tyEqual`, case `heapPointer`: `tySizeZero(E)`, neither side is the nil term | refused; upstream has an unknown value (`TypeEncoding.scala:198-213`) |
| the same with `===`, and with a pointee of structs and arrays that all have size zero, through names | the same; `tySizeZero` reduces names and goes into fields and elements (`TypeHead.scala:198-205`) | refused |
| `[2]*E`, `[2]S` | `tyOpenPointers` of the array | refused, also if all elements are nil |
| `x == S{nil, x.n}`, `S{} == S{nil, 0}` | one side is the nil term, so the comparison is of the references, as upstream's condition gives | the first is wrong, the second holds |
| `[0]*E` | no elements, no comparison | holds |
| `*int`, `*[1]int`, `[2]*int` | not of size zero | references are compared |
| `map[bool]int{true: 1, true: 2}` | `tyConstKey`: `true` is a name for the parser and no entity | "key appears twice", at the literal (T53) |
| `S{A; B}` with a predicate `P` of `A` and of `B`; `S{I; J}` with `m` in both interfaces | `tyTwice`: predicates count with the methods, and an embedded interface brings its members with their ranks (T52) | an error at the struct |

The built-in predicates of a type (`builtInReceiverPredicateSet`) are not counted.

## Ghost pointers, T57 and T58

Controls (`own/ghostpointers*.gobra`) and 24 upstream files were committed before the code. Read, not run.

| File or input | Path through the code | Lines |
|---|---|---|
| `p[i]`, `p gpointer[[4]int]` | `tyIndexLen` takes both kinds of pointer (`ExprTyping.scala:380`, T58); a constant index is checked against 4 | none, or the index |
| `p[:]`, `len(p)`, `cap(p)`, the same `p` | `tyArrayLen` takes the actual one only (`:447, 591, 601`), and `gpointer` is a kind with a rule | the slice, the argument |
| `ghost-array-fail01` | `&arr` in a ghost function is a `gpointer`; `x[3] = 42` is a ghost location; `p[0]` and `(*p)[0]` are not | 24, 26 |
| `ghost-fields-fail01` | the type is typed; the ghost separation reports the field that is not ghost | 11 |
| `ghost-read-fail01` | `*x` is `int`, and ghost since `x` is | 14 |
| `pointer-creation-fail01` | `new` in ghost code is a `gpointer` (14, 29), and in actual code a pointer (36); an actual variable of a ghost type (23) | 14, 23, 29, 36 |
| `ghost-array-simple01`, `ghost-nil-simple01`, `ghost-reference-simple01`, `ghost-write-simple01`, `pointer-creation-simple01` | no type error; the functions are refused in the lowering until heap has `gpointer` | none |
| `g.m()`, `m` of `*T` and `g gpointer[T]`; `p.m()`, `m` of `gpointer[T]` | `tySelect`: not in the set (`MemberResolution.scala:264-292`) | the name |
| `b.m()`, `m` of `gpointer[Foo]` and `Foo` embedded in `b` | `tyMember` and `tyTwice` leave it out | the name |
| `x.a`, `struct{ a int; a bool }` | `tyOwnMember` takes the later one, an embedded one first (T57) | the struct |

Still undecided, for other reasons: `range .. with` (2 files), ghost slices (`ghost-location-fail01`,
`parallel_sum`), method expressions `(*Foo).m(p)` (`ghost-pointer-receiver-fail01`), a method of `T` called on a pointer
(`ghost-pointer-receiver-simple01`), a predicate of a ghost pointer (`ghost-list`), `critical` (`spinlock`), and a
package of several files (`bounded`).

## T63, members from inside embedded types

`raw_ty_embedded_test.go` was committed before the code. Read, not run.

| Input | Path through the code | Result |
|---|---|---|
| `S{I}`: `s.M()`, `s.Mem()`; through `T{S}`, `*T`, and `type P *S` | `tySelect`: no method found, `tyFromInside` finds it through `tyChains` | refused; was "got unknown identifier" |
| `S{Foo}`, `S{*Foo}` with a predicate of `Foo` or `*Foo` | the same, by `absPredicateOf` of the embedded type | refused |
| `S{B; I}`, `M(int)` of `A` in `B`, `M()` of `I` | the core would have taken the deeper `A.M`; `tySelect` runs before it | refused; was an error at the arguments |
| `S{I; M int}`: `s.M()` | upstream takes the method before the field (`:346-372`), Go the field | refused |
| `g.N()`, `g gpointer[S]`, `N` of `*S` and of an embedded interface | the method of `*S` is not in the set, the interface's is | refused |
| `s.f`, `s.I`, `s.missing` with `S{I; Foo}` | `I` has no such member | typed, typed, an error at the name |
| `issues/001053-1.gobra:20` | refused already for its import | undecided |

## Assign such that (`raw_ty_suchthat.go`)

`own/suchthat.gobra` and the 16 upstream files were committed before the code. Read, not run.
Upstream is `AssertionEncoding.scala:133-157`: assert that a value exists, then inhale the condition.

| File or input | Path through the code | Result |
|---|---|---|
| `set-elem`, `assumes-cond` | goal `exists e :: e elem s` from `len(s) > 0`; then `e elem s` is known | agree if the solver finds the element |
| `after-use` | the goal is `true`; `x` is any integer afterwards | agrees |
| `witness-fail:8` | `exists x :: x > 0 && x < 0` | `assign_such_that_error:assign_such_that_no_witness_error` |
| `witness-nonzero:15` | the condition does not contradict anything | `assert_error:assertion_error` |
| `a[i] == a[0]` without bounds | the index is asked for every `i`; Gobra reports any failure in that assert as a missing witness | the same id |
| a choice in a loop | the variable leaves scope with the block, and the next round makes a new one; what is assigned from it is in the names that the loop forgets | nothing is kept |
| the 11 files with a type or parser error | the core had their rules already | unchanged |

## Strings (`raw_ty_string.go`)

`own/strings.gobra` and the 11 files of `features/strings` were committed before the code. Read, not run.

| File | Path through the code | Result |
|---|---|---|
| `string-comparison-simple0` | `strconv.Unquote` gives the bytes, as `GoString` has them; other bytes are another number | agrees |
| `string-length-simple0:11` | the length is that of the bytes, 4 | agrees |
| `string-slice-fail1:10, 16, 22` | the three conditions of `strSlice` as one, `precondition_error:assertion_error` | agrees |
| `string-slice-simple0` | the length of a part is `h - l`; `T("hello")` is the same string | agrees |
| `strings-fail0:9, 15, 21, 26, 31` | lengths, other literals, and an order of which nothing is known | agrees |
| `strings-fail0:38` | `0 < len(s)` is not known: `precondition_error:assertion_error` | agrees |
| `string-conv-fail2:10` | `sliceReadable` of a slice without permission: `precondition_error:permission_error` | agrees once heap has cells of `byte` (REQUESTS 20) |
| `string-conv-simple1`, `strings0` | `[]byte(s)`, quantified permission, a string in memory | undecided |
| `string-conv-fail1`, `string-slice-fail0`, `fail2` | type errors, typed before | unchanged |

What Go defines and Gobra does not know, such as `"a" + "b" == "ab"` or `"a" < "b"`, fails here as there.
The comparison of the numbers is a total order, so `s < t || s == t || s > t` holds.

## Sized integers

Upstream has one Viper type for all integer types (`IntEncoding.scala:38-44`), `0` as the zero of each, and no
bound in `variable`, `initialization` or a function's requires. A conversion between two integer types is
its operand (`TypeEncoding.scala:253`). Bounds occur in `OverflowChecksTransform` alone, which runs with
`--overflow`: asserted for expressions of executed code, and assumed there for variables, fields,
elements and dereferences. So:

- without `--overflow` no bound is stated anywhere, neither at a parameter nor for a bound variable or a
  field, and `x <= 255` for a `uint8` fails;
- with `--overflow`, as an option or in the file, the shared loader refuses the package
  (`raw_fe_load.go`, `raw_fe_check.go`), and it has to stay so until the checks of that transformation exist.

`own/sized.gobra` and 13 upstream files are pinned. The code is one line of `feScalar`, which is
frontend's: REQUESTS 20. With it `int-lit-bases-simple`, `bitwise-operators-const-simple1`, `iota-simple-01`,
`rune_values` and `000128-1` need nothing more, by reading. `literal` is registered by this lane and gives
integers of every type already.

## Ghost slices (`raw_ty_ghostslice.go`)

`own/ghostslices*.gobra` and 3 upstream files were committed before the code. Read, not run.

| File or input | Path through the code | Lines |
|---|---|---|
| `ghost-location-fail01` | `p[0]` with `p []int` in ghost code is no ghost location (`feSeparation.location`), one of `ghost []int` is; `gp := p` keeps the type | 15, 17 |
| `var a ghost []int = s`, `s []int`, and the reverse | two types (`TypeIdentity.scala:32-33`), neither assignable to the other | the declaration |
| `func f(s ghost []int)` in actual code | the ghost separation: a ghost type for a parameter that is not ghost | the parameter |
| `make([]int, 2)` in ghost code | the ghost separation (`GhostWellDef.scala:160-162`) | the `make` |
| `ghost []int{0: 1, 0: 2}` | `tySliceLit`, the same rule (`Assignability.scala:244-248`) | the literal |
| `for i := range g` | `flowRangeTyping` takes arrays and slices only, as `StmtTyping.scala:131-138` does | the range |
| `slice-to-seq-simple1`, `simple2`, `termination-simple-01`, the 3 `parallel_sum` | typed further than before; refused for quantified permission and what KEYS.md lists | undecided |

So one file, `ghost-location-fail01`, gets its verdict from this item, by reading.
