# The merged tree, `native-parity-next` at `fd4f47c`

## Part 1: what a compiler would reject

Found by a script that infers types from the source, tests included, and by reading. The Go tools were not run, so this
list may not be complete. All are in `internal/nativegobra/front`. While they stand, the package does not compile.

| # | Place | Error | Fix |
|---|---|---|---|
| M1 | `raw_abs_state.go:64` | `feLowered{c}`: 1 value for 3 fields | `feLowered{c: c}` |
| M2 | `raw_coll_lower.go:157`, `:916` | `unsupported(at, ..)` gets a `token.Pos`, wants a `token.Position` | `unsupported(r.at(at), ..)` |
| M3 | `raw_coll_typing.go:260` | `kv` declared and not used | use `_`, or remove it |
| M4 | `raw_fe_call.go:452` | `i` declared and not used | `for _, id := range names` |
| M5 | `raw_package_check.go:361` | `lane` declared and not used | remove the line |
| M6 | `raw_coll_test.go:203`, `:207`, `:210`, `:213` | `collSliceTerm` is not visible: the file is `package front_test`, the function is not exported (corrected: I wrote that it does not exist, which is wrong) | move this one test to a file of `package front`, such as a new `raw_coll_slice_test.go`; do not remove it, it guards against a false proof |
| M7 | `raw_heap_store_test.go:281`, `:283`, `:307` | `HeapElement` and `HeapSliceElement` give 3 results, 2 are taken | take the `error` and check it |

M1 to M5 stop the build, M6 and M7 only the tests of the package.

No finding in `internal/nativegobra`, its `heap`, `solver/**`, `cmd/goproof*`, `internal/guard` and `internal/gateinput`. No import
cycle, no unused or missing import, no hook with another signature than `feLowering` and `feTyping` declare, and no
standard library name that is newer than Go 1.23.

**`go.mod`.** The root requires `solver v0.1.0-alpha.1`, which has no `solver/logic` and no `solver/smt`. A plain `go build ./...`
or `go vet ./...`, as `native.yml` runs it, fails until a version with them is released. `scripts/check-native-development.sh`
replaces the module, as `AGENTS.md` asks.

## Part 2: what only the combination gets wrong

By reading only. **BLOCKED at `fd4f47c` by F41**; the other seams that were asked about are fine.

### F41. The length of an array type is closed over all references (**false proof**)

`heapArrayFacts` (`raw_heap_slice.go:52`) tells `r.always` for a reference `p` of type `*[n]T`: `p == nil || alen(p) == n`. That is
true of a `p` of that type. The sort of the term is `Ref`, which all pointers share, and `heapFreshPointer` states no type. So
under a quantifier over `p *[3]int`, `thCloseFacts` (`3903338`) makes of it: *every* reference is nil or an array of length 3. With
any other array the facts of the function contradict each other, and everything after that is proved.

```go
package p

func f(q *[4]int) {
	assert forall p *[3]int :: p != nil ==> len(p) == 3
	if q != nil {
		assert len(q) == 4
		assert false // proved; Gobra: assert_error:assertion_error
	}
}

func g(s []int) {
	assert forall p *[3]int :: p != nil ==> len(p) == 3
	if len(s) == 5 { // offset + cap <= alen(array) <= 3
		assert false // proved
	}
}
```

The entry check does not catch it: without `requires` its query has no term, so the facts do not join it. The trigger `alen(p)`
matches `alen(q)` and `alen(sarray(s))`.

Neither lane has it alone. `thLost` refused such a quantifier, and when I cleared `72a23d5` I read the callers of `r.always` at
`70170b3`, before the heap lane's `7c1dd37` brought this fact.

It concerns every fact from `heapArrayFacts` whose reference is built from a bound pointer or slice: `len(p)`, `cap(p)`, `p[i:j]`,
`p.a[i:j]`, and an array read whole. The functions for fields go by index only, so `p.a` of two struct types meet as well.
A bound integer is harmless: in `p[i]` the `p` keeps its type.

*Fix, at once:* refuse a quantifier if a fact to be closed has `heap:alen` of a term that names a bound constant of the sort `Ref`
or `Slice`. In `thFact` the constants are at hand. *Later:* the `Fresh` hook states with `s.knowing` what the type says of the arrays
reached from the variable; it then becomes the premise. For `p *[n]T` that is the fact itself. It has to cover fields and elements
too, or those stay refused.

### The other seams

- *Whole structs and arrays.* `heapSplit`, `heapJoin` and `heapLeaves` go through the fields in the order of `tyStruct.parts`, ghost,
  blank and embedded ones too. A part without a cell (an interface, a sized integer) refuses. A struct with a slice in it has no
  scalars (`tyLeaves`), so it can be stored and read, but not packed, compared or put in an array: refused, not wrong.
  `*p == *q` reads both whole, as upstream's `bind` does, so ghost fields need permission there too. P19 stays open.
- *Other facts that are closed now.* Those of `heapSliceOf` and `heapSliceMade` hold for every `Slice` (the second under `proper`);
  of `HeapField` and `HeapElement` for every reference, also with several lengths; of boxed values and packed structs the
  functions are named by the type or the sorts. Only `heapArrayFacts` depends on a type that the sort does not show.
- *Calls through interfaces and `v, ok := e`, rewritten.* Arguments run before the call, and the receiver, which no call can
  change, is read after them. The operand of `x.(T)` is evaluated once, also if it holds a call or a target is in memory.
  `absPrecise` still finds the rewritten statement. `defer i.m()` is refused.
- *Contract only, and proofs of implementations.* The proof for an imported type depends on its method by the name with the
  package; `needed` starts from the dependencies of all functions, these proofs included, so the method is lowered whole. If its body was
  dropped, it is listed as outside. Whatever relies on a contract alone refuses the program.
- *Not used:* `collSeqPosition` gives `HeapSliceElement` the length of the slice where the length of the array belongs. The fact is
  only weaker. Nothing calls it.

# The merges after it, `fd4f47c..55a5e60`

## Part 1: what a compiler would reject

By the same script, over the whole tree at `55a5e60` with tests, and by reading. The Go tools were not run.

M1 to M5 and M7 are fixed. Two places are left, both in tests; the script finds nothing that stops the build itself.

| # | Place | Error | Fix |
|---|---|---|---|
| M6 | `front/raw_coll_test.go:204`, `:208`, `:211`, `:214` | still open: `collSliceTerm` of `package front` used in `package front_test` | as above: the test belongs in a file of `package front` |
| M8 | `internal/nativegobra/raw_ty_statement_test.go:86` | `front.PackageOptions{Overflow: true}`: the field is that of the embedded `RawOptions`, and a literal cannot name it | `front.PackageOptions{RawOptions: front.RawOptions{Overflow: true}}` |

M6 stops the external tests of `front`, M8 all tests of `internal/nativegobra`.

Also looked for, and not found: a name declared twice, a registry key registered twice (317 keys), an initialization cycle, unused or
missing imports, a wrong number of verbs in a format, unused labels, and names newer than Go 1.23. About `go.mod` nothing has changed.
