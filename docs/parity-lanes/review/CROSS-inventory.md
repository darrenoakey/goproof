# Cross review by the inventory lane

From reading only: nothing was compiled or run, so each program below is a prediction.
`U:` is `src/main/scala/viper/gobra/` of Gobra v26.09 (`d2c5af5`), `F` is
`internal/nativegobra/front`.

| | Severity | Where | State |
|---|---|---|---|
| V1 | low: the right error on the wrong line | types, `raw_ty_suchthat.go:54-58` | open |
| V2 | low: a wrong error id, not of the reviewed commit | collections, `raw_coll_convert.go:48` | open |
| V3 | low: a correct file is refused | abstraction and types, `tyFromInside` without depths | open |
| V4 | medium: a type error for legal Go and Gobra, older than the reviewed commit | front end, `raw_fe_walk.go`, `method` | open |
| V5 | low: a report of an older verifier is read without a word | flow, `package.go:58`, `survey_compare.go:159` | fixed, `86799d2`: reports are version 2, and the survey refuses any other |
| V6 | low: a weak control, older than the reviewed commit | `survey_compare.go`, `own < declared` | fixed, `0b4b745`, with S2 of `CROSS-solver.md` |
| V7 | low: a weak control | `survey_compare.go`, exit 0 with an import that failed | fixed, `f1bec62`, at exit 1 too |
| V8 | low: a right proof would count as undecided, older than V6 | `survey_compare.go`, `declaredMembers` | fixed on `lane/inventory` ("V8:"); it turns undecided into agree |
| O1 | low: one sort for every slice, heap lane, not reachable by a typed program | heap, `raw_heap_slice.go:30` | for the heap lane |
| O2 | low: `comparable` of a struct with a ghost interface field, not reachable | collections, `raw_coll_gomap.go:152-157` | not reachable while `TypeTyping.scala:59` is kept |

## 1. lane/types, `f722503..8901de2`: `var x T :| P`

Read: `raw_ty_suchthat.go`, `raw_ty_statement_test.go`, `own/suchthat.gobra`, `TRACES.md` and the
pins; and what the code calls, as it is at `8901de2`: `thQuantifier`, `thClose`, `thCloseFacts`,
`check`, `defined`, `silently`, `fresh`, `uniqueLocals`, `writes`, and the handlers that record a
point while P is evaluated.

Upstream (`U:translator/encodings/typeless/AssertionEncoding.scala:133-157`) is
`assert exists x' : T :: P[x -> x']; inhale P`. The code does the same.

| Asked | Read |
|---|---|
| a witness is shown first | `check` records the goal before anything is assumed. If `thQuantifier` refuses, `r.err` stops the function. If the goal is literally false the path ends after the point |
| P assumed although the check failed | the path goes on with P, as after Viper's `assert`, but the recorded point keeps the function from being proved |
| the error id | `ViperWriter.scala:422-431` turns every `AssertFailed` of that statement into it, whatever the reason, so rewriting the reasons is right. What is a function application upstream keeps its id, and does here: the precondition of a pure function, `load_error`, a type assertion, a repeated map key |
| the position | V1 |
| only P is known afterwards | `fresh` gives a new value to a name that is new in each round and in each scope. `silently` drops the points of the second evaluation, which were recorded for every value |
| T's bounds | without `--overflow` Gobra states none for integers, and native refuses the sized ones here. The facts that are used are those of `Fresh`, such as the length of an array; that is an axiom upstream (`ExclusiveArrayComponentImpl.scala`, `emb`), so it holds of `x'` too |
| the old value of a hidden `x` | the name is renamed with all its uses; in P it is the new one, as upstream, where `NameResolution.scala:63` declares it |
| several variables, permissions, impure P | a syntax error, and type errors of `condition`, as `GhostStmtTyping.scala:45-49` has them |
| ghost and actual | the entity is ghost, as `NameResolution.scala:66`; ghost separation decides about its uses |
| a loop around it | it writes no variable that the head knows; what is assigned from it is an ordinary assignment, which the head forgets |
| `r.always`, `r.define` | not used here. What the reads in P add is closed over the bound variable by `thCloseFacts` |

### V1. A failure inside P is reported where it is, not where P starts

`ViperWriter.scala:423` gives the `assert` the position of P, and the error is that of the statement.
So also an index out of range inside P is reported at the start of P. Native changes the reason of
such a point and leaves its position, which is that of the index. On one line nobody sees it, since
only lines are compared. All upstream files have P on one line.

```gobra
package p

func f(a [4]int) {
	//:: ExpectedOutput(assign_such_that_error:assign_such_that_no_witness_error)
	var i int :| i != 7 &&
		a[i] == a[0]
}
```

Native reports line 6, upstream line 5. For the survey that is an error without an annotation and an
annotation without an error, so a disagreement, never a false proof. Fix, in the loop at line 54:
`r.points[i].Position = r.at(feUnparen(cond).Pos())`, and the same position in `check` at line 59:
upstream drops the parentheses around P (`ParseTreeTranslator.scala:1120`), so `(` on a line of its
own is not where P starts.

### V2. `seq(s)` without permission has the id of the statement (collections)

Found on the way; it is not in this commit and blocks nothing here. `collSliceToSeq` records its
precondition with `r.defined`, so in an `assert` the id is `assert_error:permission_error`. Upstream has
a function there, and `SliceEncoding.scala:137` gives `load_error:permission_error`, as
`CONVERT.md` says too. The pinned file `features/slices/slice-to-seq-fail1.gobra` shows it:

```gobra
func test1(s []int) {
  //:: ExpectedOutput(load_error:permission_error)
  assert len(seq(s)) == len(s)
}
```

Inside `:|` the wrong prefix also makes it a missing witness. With
`r.check(s, termBool(readable), failure("load_error", "permission_error"), at)` both are right.

**CLEARED at `8901de2`.** V1 can only give a wrong line, for a P of several lines; it should be fixed in
the next commit of the lane.

## 2. lane/abstraction, `433aa3e..69c7cb6`: `raw_abs_interface.go`

Read: the change of that file and its uses (`missing`, `absPairsOf`, `absLast`, `absUndefined`,
`absProofMethod`), `raw_abs_member_test.go`, `controls/embedded-next-to-interface.gobra`; and what it calls:
`method`, `tyMember`, `tyChains`, `tyFromInside`, `tyGhostReceiver`, `absPredicateOf`, `absEmbeds`. Not read: the rest
of the range, which belongs to T61.

Upstream's set for an implementation is `nonAddressableMethodSet` (`U:frontend/info/implementation/resolution/MemberResolution.scala:272-280`):
the methods that `T` declares for `T`, or for `T` and `*T` if the type is `*T`, at depth 0, and what embedded
fields promote, with any receiver but `gpointer`, at the depth of the field. Of two depths the smaller wins
(`AdvancedMemberSet.scala`, `union`); an interface inside an interface counts as one more (`promoteItf`).

| Shape | Upstream | Here |
|---|---|---|
| own method with a receiver that is in the set | own | own |
| own method for `*T`, type `T`, nothing promoted | none | none |
| own method for `*T` or `gpointer[T]`, something promoted behind it | the promoted one; Go has none for `T` | stops, `absNotOwn` |
| promoted method, no interface or predicate of that name inside | the shallowest | the same, `tyChains` |
| `struct{ B; I }`, `I` as deep as the method or less deep | `I`'s, or an error for two | stops |
| the same, `I` deeper | the promoted method | stops: V3 |
| a promoted method whose receiver is `gpointer` | not promoted; a deeper one counts | the same, `tyMember` |
| two methods at one depth | an error at the struct (`TypeTyping.scala:119`) | the same, `tyStructMembers` |
| a predicate of that name inside | it takes part in the same order | stops |
| a struct type without a name | the promoted one | none, so a type error: V4 |

I found no shape in which the wrong method is taken. `tyFromInside` asks for the name at any depth, so nothing with
a method and an interface member of one name comes through. A stop is a panic with `feStop`, and every caller is
below a place that recovers it: `guarded`, `feCheckFile`, `flowLoad`.

### V3. A deeper interface stops a file whose method is clear

```gobra
package p

type I interface {
	m() (r int)
}

type B struct{}

func (b B) m() (r int) {
	return 1
}

type C struct{ I }

type T struct {
	B
	C
}

func call(i I) (r int) {
	r = i.m()
	return r
}

func main() {
	var t T
	x := call(t)
}
```

`m` of `B` is at depth 1 and that of `I` at depth 2, so Go and Gobra take `B`'s. Native stops, in `absMemberOf`
and before it in `tyResolve`; `tySelect` does the same for `t.m()`. It was undecided before this commit too. All
three can ask instead whether the chain of `tyFromInside` is as short as the path of the method or shorter:
the depth of an interface member is at least the length of that chain, so a strictly shorter path is safe.

### V4. A struct type without a name has no promoted methods

```gobra
package p

type I interface {
	m() (r int)
}

type B struct{}

func (b B) m() (r int) {
	return 1
}

func main() {
	var i I = struct{ B }{B{}}
}
```

Go and Gobra accept it: `pastPromotions` starts at a `StructT` as well as at a declared type. `method` returns
nothing unless the type has a name, before it asks `tyMember`. `absEmbeds` looks for interfaces and predicates
only, so `absMemberOf` gives nil, and `missing` says that the type does not implement `I`: a type error for a legal
file, which CONTRACT.md forbids. `x.m()` for an `x` of that type is an unknown identifier in the same way.
Both are so at `433aa3e` and on `native-parity-next`. No upstream file has the shape that I searched for, a literal or
variable of an unnamed struct with one embedded field. Fix, in `method`: skip only the look-up in `c.methods` if the
type has no name, and ask the `Member` hooks all the same; `tyStep` reads a struct without a name already.

**CLEARED at `69c7cb6`**, for `raw_abs_interface.go` and its tests. V3 is only undecided, V4 is older and not made
worse. `raw_abs_typing_test.go` uses `absSameTree`, which this commit does not have, so it has to come with T61.

## 3. lane/flow, `60d5dd5` only: `cmd/goproof-native` and `cmd/goproof-parity`

Read: the change, `verifyPackage`, `packageVerdict`, and `compareRun`, `classify`, `refuted`, `provedOver` and
`declaredMembers`; and where `Imported`, `Needed` and `ContractOnly` are set (`raw_flow_packages.go:704-708`,
`raw_package_exec.go:72-79`).

| Asked | Read |
|---|---|
| a member left out and not noticed | Y2 is closed: an imported function counts neither in `own` nor in `provedOver` nor as the open function of `refuted`. One more way remains, V6 |
| an old report without the field | it is read as "not imported", V5 |
| an imported dependency that failed and disappears | not from the verdict or the exit status: `missing` counts every needed one that is not proved, listed or refused, and `packageVerdict` gives 2 unless a function of the package is refuted. That part is not changed. The survey does not check it, V7 |
| Y3 | the new sentence is true: `ContractOnly` is "no function whose body was checked depends on it" |
| both routes set the field | yes, for lowered functions and for refused ones |

### V5. An absent field means two things

`Imported` is written with `omitempty`, so a report says nothing for a function of the package, and an older report says
nothing for an imported one. The schema is `goproof-native-package-v1` in both, so the survey cannot tell. Rows
are kept by the digest of the verifier and not of the comparer (`survey.go:259`, `:489`), so a new `goproof-parity` with an
older binary, or with the rows of one, is a normal way to get there. Then Y2 is open again, without a word. With

    // p/f.gobra                      // q/f.gobra
    package p                         package q
    // ##(-I ./)                      func Used() {}
    import "q"
    func a() { q.Used() }
    func b() { assert false }

an older verifier that left out `b` would list `a` and `q.Used`, both from `f.gobra`: `own` is 2 and `declared` is 2.
A `contract-only` function of an older report is counted now too, but that gives `contradictory-report`, so it is
seen. Fix: drop `omitempty`, read the field as `*bool`, and call a function without it a `contradictory-report`.

### V6. A check that a lane adds stands in for a function that is missing

`own` counts every listed function of the file. `absContracts` lists one for each method of an interface,
`absProofs` one for each generated proof, and an outline has one. `declaredMembers` counts none of these. So:

```gobra
package p

type I interface {
	m() (r int)
}

func a() {
}

func b() {
	//:: ExpectedOutput(assert_error:assertion_error)
	assert false
}
```

A native that left out `b` would list `a` and the contract of `I.m`: 2 of 2. Here the annotation still gives a false
proof; without one the file would agree. It takes a second mistake in native, the one this control is for, and it was
so before this commit. Fix: let `declaredMembers` give the line of each `func` and `pred` at the top level, and ask for a
proved function of the file on each of these lines, as `provedOver` already goes by lines. Keep the count for
`implements`, which has no function of its own.

### V7. Exit 0 with a needed import that failed would agree

At exit 0 the survey skips every imported function, whatever its status. Before, one from a file of the same name
was looked at. The verifier gives 2 if a needed one is not proved, so this is a second control only:

    {"verdict":"proved","exit_code":0,"functions":[
      {"function":"a","file":"f.gobra","status":"proved"},
      {"function":"Used","file":"q.gobra","status":"refuted","imported":true}]}

agrees. It cannot simply be refused, since in the older route an import that nothing uses may be undecided at
exit 0 (`Needed` is not set there). Fix: write `needed` into the report as well, and at exit 0 call a needed function that is
neither `proved` nor `contract-only` a `contradictory-report`.

**CLEARED at `60d5dd5`.** None of the three changes a verdict of native, and each needs an older binary or a mistake in
native to matter. V5 is the one to fix before the first real run, since its rows will be kept.

### V8. A predicate without a body is asked for and never listed

Found while V6 was fixed. `declaredMembers` counts every `pred`, but `absFunctions` makes a check only for one with a body
(`m.Body == nil` returns). If nothing makes up for it in the count, a proof of the file is `members-left-out`:

    package p
    pred P(i int)
    func f() {
    }

Lists `f` only, 1 of 2. Four files of `FIRST_RUN.txt` have such a predicate and no annotation:
`features/defunc/includes/preds/predicate.gobra`, `issues/000308.gobra`, `issues/000169/pkg2/imported.gobra` and
`issues/000351/pkg/f.gobra`. An `implements` in a clause is counted the same way; none of the files to run has one at the start
of a line. A fifth file, `features/interfaces/embeddedInterfaces5.gobra`, has `(*X) implements C` where C has only predicates: that
needs no proof, so none is listed. All of this only takes an agreement away.

Fixed after the integrator's decision, for it turns undecided into agree. Left out: a
predicate without a body, and `implements` in a clause, and `implements` of an interface that has no method for certain. `count` is gone, as
functions, bodies and proofs are each asked for by their kind. An interface that is imported, unknown, declared twice, an
alias, or embeds such a one is still asked for. `TestOnlyWhatNeedsAProofIsAskedFor` has a file that lacks a proof next to each.

`embeddedInterfaces5.gobra` stays undecided all the same: native refuses it, since `uncovered` finds no function for its
`implements`. That is request 15 of `inventory/REQUESTS.md`.

## 4. lane/collections, `1c4c3e1..363ef9a`: elements of collections

Read, at `363ef9a`: `raw_coll_element.go`, `raw_coll_gomap.go` (`collPartOf`, `collStructPart`,
`collPart.comparable`, `has`, `lookup`, `several`, `lit`, `assign`), `raw_coll_lower.go`
(`collChecked`, `collItem`, `collItemValue`, `collElemValue`, `collMultiplicityValue`,
`collDictSeveral`, literals and zero) and `raw_coll_typing.go` (`collCap`, `collElem`,
`collMultiplicity`), against the four diffs: `2e74bd9` (elements of structs, pointers,
interfaces, slices, maps, ADTs and domains), `ef0da9b` (`collChecked` gives the single value),
`dd9d5a8` (`v, ok := d[k]` of a dictionary) and `363ef9a` (`cap` of a collection is a type
error). The lanes that the code calls were read as they are at `363ef9a`: `absRun.sortOf`,
`comparable`, `toItf` (abstraction), `tyZeroStruct`, `tyStructValue`, `tyFreshStruct`, `tyInto`
(types), `heapSliceOf`, `heapElemSort` (heap), `tyMapType` (types).

### What upstream does, with lines

| | Upstream (`U:`) | Native at `363ef9a` |
|---|---|---|
| element type of `seq[T]`, `set[T]`, `mset[T]`, `option[T]`, both of `dict[K]V` | `T.withAddressability(mathDataStructureElement)`, which is `Exclusive` (`ast/internal/Program.scala:1503-1555`, `theory/Addressability.scala:71`) | `feUnder(c).Elem` as the typing made it (`collElemOf`) |
| exclusive struct | a tuple of **every** field's sort, ghost fields included: `cptParam` maps all fields and only tags them (`translator/encodings/structs/StructEncoding.scala:27-29, 40-44, 57-64`) | `collStructPart`: one part for every `feUnder(t).Fields`, `Ghost` ones too (`raw_fe_walk.go:194`, `raw_ty_struct.go:103` keep them); `tyStructValue`, `tyZeroStruct`, `tyFreshStruct` give one part per field, so `len(w.parts) == len(p.fields)` holds |
| `*T` as an element | `PointerT` forces its pointee shared (`Program.scala:1569, 1576-1577`), so an element `(*T@)°` has the sort of `T@`: `Ref` for every kind (`PointerEncoding.scala:27-33`; `Int@`, `Interface@`, `Slice@`, `Struct@` are all `vpr.Ref`: `IntEncoding.scala:40-46`, `InterfaceEncoding.scala:54-59`, `SliceEncoding.scala:46-51`, `StructEncoding.scala:62`) | one `heapRefSort()` for every pointer (`absRun.sortOf`, `raw_coll_lower.go` `pointer`, `gpointer`) |
| interface as an element | one sort for every interface, `vprInterfaceType` (`InterfaceEncoding.scala:54-57`) | `absItfSort` (`absRun.sortOf`) |
| slice as an element or a field | `Slice[T]`, one sort per element sort (`translator/library/slices/SlicesImpl.scala:15-17`, `SliceEncoding.scala:48`) | one `Opaque("Slice")` for all (`raw_heap_slice.go:30`, heap lane `7c1dd37`); see O1 |
| `elem`, `in` | plain `SeqContains` / `AnySetContains` (`sequences/SequenceEncoding.scala:137`), `0 < x # m` for a multiset and `in.Contains` for a map (`frontend/Desugar.scala:4649-4653`); the left side is converted to the element type (`:4648`) | `collElemValue`: `SeqHas`, `SetHas`, `0 < BagCount`, `collMapElem`; `collItem(.., convert=true)` |
| equality of interfaces | `EqCmp` on the interface sort, a value of another type is put into the interface first (`InterfaceEncoding.scala:121-134`) | `tyInto` → `toItf`, then the term |
| struct read from a collection | the tuple, by its static type | `collPart.value` rebuilds `tyStruct{t: p.t, parts}`, so the Go type is kept; a pointer field is `heapPointer`, an interface field `absItf`, a slice field `heapSliceOf(.., elem)` with the element sort of the static field type |
| `m[k]` of a Go map | `assert(isComp, m == nil ? dflt(V) : contains ? lookup : dflt(V))`, the comparability of the key is checked only when the result is used (`translator/encodings/maps/MapEncoding.scala:380-401`) | `collMapLookup`: `has` checks the permission, then `comparable` with `assert_error` / `key_not_comparable_reason`, then `Ite(there, DictGet, zero)` |
| `v, ok := m[k]` of a Go map | `SafeMapLookup`: `res := lookupVal; ok' := okCond` (`Desugar.scala:2112`, `MapEncoding.scala:235-258`) | `collMapSeveral` |
| `d[k]` of a dictionary | `MapLookup([e],[idx])`, no check of the key (`translator/encodings/maps/MathematicalMapEncoding.scala:55, 96`) | `collDictIndexValue`, no check |
| `v, ok := d[k]` of a dictionary | `Conditional(idx in MapKeys(d), d[k], DfltVal)` (`Desugar.scala:2118-2133`) | `collDictSeveral`: `Ite(SetHas(DictKeys(d), k), DictGet(d, k), absent)`, `ok = SetHas(DictKeys(d), k)` |
| default of an absent key | `DfltVal(Struct{F})` = a tuple of the default of each field, ghost ones included (`StructEncoding.scala:205-206`) | `collDefaultOf` → `p.term(tyZeroOf(t))` → `tyZeroStruct`, one part per field |
| `#`, `some(v)`, update | no conversion (`Desugar.scala:4656-4659, 4671-4677`) | `collItem(.., convert=false)`, which stops the run on a type that does not fit |
| `domain(mm[1])`, `mm` a `dict[int]dict[int]int` | `mm[1]` has the type of its single value as an operand; `domain` takes `Single(_: MathMapT | _: MapT)` (`typing/ghost/GhostExprTyping.scala:234-237`) | `collChecked` gives the single value of a `single` kind |
| `cap` of `seq`, `set`, `mset`, `dict`, `option` | a type error on the operand: `expected an array or slice type, but got $typ` (`typing/ExprTyping.scala:598-607`; `GhostExprTyping.scala:511` only recurses) | `collCap` reports the same text at `call.Args[0].Pos()`, for the five collection kinds only; `slice`, `ghostslice`, `pointer` and `array` stay with the heap and types lanes, so nothing is shadowed |
| key type of a Go map | comparable **and** without ghost fields, a type error on the map type (`typing/TypeTyping.scala:57-59`) | types lane, `tyMapType` (`raw_ty_type.go:121-144`), before any lowering |

### Asked and found

- **An element that loses its Go type (P28).** None in these four commits. The sort of a
  pointer element is one `Ref` upstream too (row 3), so the shared sort is Gobra's and not a
  divergence; a struct, a pointer, an interface and a slice come back as the value that their
  lane gives, with the static element type (`collPart.value`, `heapSliceOf`).
- **Equality, membership and multiplicity for structs with ghost fields, interfaces and
  slices.** Membership is the Viper term of the element, as upstream (`Desugar.scala:4648-4653`).
  A struct is a tuple with all fields, ghost ones too, so two structs that differ in a ghost
  field are two terms, as upstream. A struct with a ghost field cannot be a Go map key at all
  (`TypeTyping.scala:59`, types lane), so no comparison of such keys exists. A slice is not
  comparable (`Comparability.scala:50`, `feComparableIn`), and `elem` of a set of slices is a
  type error on both sides.
- **The zero value of an absent key.** The same terms (row 11). `collDefaultOf` is used once
  per gap in a sequence literal too (`2e74bd9`), where upstream puts `DfltVal(elem)`.
- **`v` and `ok` of an absent key.** `v` is the zero value and `ok` is false, for a Go map
  and for a dictionary (rows 8, 10).
- **A false type error on a correct upstream file.** None found. `cap` is typed for the five
  collection kinds only; `len` of a `dict` is untouched (`ExprTyping.scala:588`).

### O1. One sort for every slice, older than the reviewed commits (heap lane)

Upstream's slice sort is `Slice[T]`, one per element sort; the heap lane gives every slice the
one opaque sort `Slice` (`raw_heap_slice.go:30`, taken in `7c1dd37`). `collStructPart` names
the datatype of a struct by the sorts of its fields, so `struct{ s []int }` and
`struct{ s []bool }` are both `go struct(Slice)`, where upstream has `(Slice[Int],)` and
`(Slice[Bool],)`. This cannot be reached by a typed program: `collItem` with `convert=false`
stops on a type that does not fit, `tyInto` converts only where Gobra does, and a slice read
back gets the element sort of the static field type. It is the heap lane's model and is named
here so that the first real run looks at a file with a slice inside a struct inside a
collection (`features/maps/maps-nested*` has none; nothing in `FIRST_RUN.txt` has, by a read of
the registry keys). Not a finding against `363ef9a`.

### O2. `comparable` of a struct looks at ghost fields too (not reachable)

`collPart.comparable` ANDs over all parts, ghost ones included; upstream's dynamic
`isComparable` of a struct skips them (`StructEncoding.scala:260`). The difference needs a
ghost field of interface type whose value is not comparable, and a Go map with that struct as
its key type, which `TypeTyping.scala:59` refuses and `tyMapType` refuses. A dictionary asserts
no comparability at all, as upstream. So it is not reachable by a file that types. A program
that would show it if the typing rule were ever relaxed:

    package p
    type S struct { n int; ghost g any }
    func f(m map[S]int, s S) int {
        s.g = []int{1}
        return m[s]
    }

Upstream: `assert(isComp, lookupRes)` with `isComp = True`, so the body is about the permission
only. Native at `363ef9a`: `comparable(s.g)`, false for a slice, so `assert_error` on
`key_not_comparable_reason`. Today both give the type error of `TypeTyping.scala:59` first.

### Verdict

CLEARED at 363ef9a. No proof-side check is needed: these four commits are typing and lowering,
and every rule above was read against its upstream line. O1 is for the heap lane, O2 for
whoever touches `TypeTyping.scala:59`.
