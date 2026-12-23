# Requests of the collections lane

Written against `LOWERING.md` (`b554e09`), `INTEGRATION.md` (`60ab695`) and
`solver/API.md` (`6e21d97`). Nothing has been compiled. Until an item here is
answered, `F/raw_coll_types.go` and `F/raw_coll_typing.go` do not build,
which is the intended failure: no collection file is decided by silence.

## 1. Frontend: names, settled and still missing

Settled (`lane/frontend` `cd10231`, merged): `c.report`, `c.refuse`,
`c.typeOf`, `feBad`, `c.pure(e, strong)`, `feConstInt`; for the lowering
`feTypeOf` and `feConstOf` with the names this lane calls, the `feAddLowering`
registry, and `loadSharedPackage`. `call:len` is lane/types'; this lane keeps
`call:len:seq`, `:set`, `:mset`, `:dict`, which the walk looks up first. No
typing or lowering key is registered twice (checked over both lanes).

Settled too: the frontend's literals, arithmetic, `&& || !` and assignment
are on `native-parity-next`, and with `lane/types` every key the 95 pinned
typing files need is owned. The three that had waited for arithmetic on a
multiset operand are decided by `feArithmetic` (`-`, `+`) and `tyComparison`
(`<=`), each reporting on the annotated line.

Still open, a rule rather than a name:

- `intExprWithinTypeBounds` for `multiset-multiplicity-fail3` (section 6),
  which is not among the 95.
- For the ground test: `front.Function` has a start position and no end. To
  test "a function is proved although an error is annotated in it" exactly,
  the lowering would record each function's end line: `End int` on
  `front.Function`. Until then the test bounds a function by the start of
  the next one, which is exact for the top-level functions of one file.

(An earlier item here said `r.fail` was defined on no branch. That was wrong:
it is a method of `jumpLane`, which `jumpRun` embeds.)

## 2. Frontend: shapes followed, and the lowering hook

Resolved. The handlers follow the parser of `lane/frontend` `5ffcb38` and the
registry of `4793865`:

| Construct | Node |
|---|---|
| `seq[T]`, `set[T]`, `mset[T]`, `option[T]` | `feForm{Op: kind, Args: [T]}`; `dict[K]V` is `feForm{Op: "dict", Args: [K, V]}` |
| `seq[T]{..}` | `*ast.CompositeLit`, `Type` the type form, `Elts` elements or `*ast.KeyValueExpr` |
| `seq[a..b]` | `feForm{Op: "seq range", Args: [a, b]}` |
| `x elem s`, `x # m`, `s union t`, `xs ++ ys` | `feForm{Op, Args: [l, r]}`, a two-argument `feBinaries` entry |
| `xs == ys` | `*ast.BinaryExpr` |
| `xs[i]`, `xs[a:b]` | `*ast.IndexExpr`, `*ast.SliceExpr` (`Slice3` for a capacity) |
| `xs[i := v]` | `feForm{Op: "update", Args: [xs, i, v, ..]}` |
| `seq(x)` | `feForm{Op: "to seq", Args: [x]}` |
| `len(c)` | `*ast.CallExpr` |
| `none[T]` | `feForm{Op: "none", Type: T}`, `Args` empty (review T28) |
| `some(e)`, `get(o)` | `feForm{Op: "some"|"get", Args: [e]}` |

Keys registered by `raw_coll_typing.go`: `type:` the five kinds; `lit:` four;
`form:seq range`, `form:set range`, `form:mset range`; `bin:` `elem`, `#`,
`union`, `intersection`, `setminus`, `subset`, `++`; `bin:==` and `bin:!=`
with `:seq`, `:set`, `:mset`, `:dict`, `:option`; `index:seq`, `index:dict`;
`slice:seq`; `form:update`; `call:len` and `call:len:` the four kinds;
`form:to seq|set|mset|dict`; `form:none`, `form:some`, `form:get`, `form:domain of`, `form:range of`.

**Still asked.** Section 1's names, with the Kind `feCheck.typeOf` returns for
an invalid or unknown child, so that `collChild` recognises them; and the one
hook the lowering needs. `raw_fe_lower.go` does not exist yet. This lane
provides a single entry point and asks the dispatcher to call it for every
expression whose key this lane registered:

```go
// in F/raw_coll_lower.go (this lane)
// collValue gives the meaning of a collection expression, as a collValue
// holding its *logic.Term. own is false for an expression that is not this
// lane's.
func collValue(r *jumpRun, e ast.Expr, s jumpState) (any, bool)
// collSort is the solver sort of a collection feType, or nil.
func collSort(t *feType) *logic.Sort
// collZero is the value a variable of a collection type starts with.
func collZero(r *jumpRun, t *feType) (any, bool)
```

`collValue` also answers `==` and `!=` when either side is a collection, and
`zero` calls `collZero` for a type whose `collOf` is not nil.

`raw_coll_lower.go` is written: `collValue` lowers every construct of
OPERATIONS.md to one `collValue{term}` and records `r.defined` for each
sequence index and update clause, and `r.check` for a dictionary literal's
distinct keys. One limit to know: `seq[int]{2, 1, 5:3, 124:5, 127:9, 1000:12}`
(`seq-literal-simple2` test5) becomes a 1001-element `SeqLit`, where Gobra
chunks gaps into `emptySequence(n)`. If `Limits.Elements` is below 1001 that
file is Unknown, not wrong; say so and I will chunk it as Gobra does.

and in the frontend's dispatcher, before its own cases:

```diff
 func (l *feLowering) value(r *jumpRun, e ast.Expr, s jumpState) (any, bool) {
+	if v, own := collValue(r, e, s); own {
+		return v, true
+	}
```

## 3. Integrator: index errors

Resolved. This lane records `r.defined(s, goal, "seq_index_negative_error", at)`
and `r.defined(s, goal, "seq_index_exceeds_length_error", at)` before each
sequence index and update clause is used (`INTEGRATION.md` section 6); the
executor builds the id from `r.site`.

## 4. Solver: facts the ground files need

As exact obligations from real fixtures, in `solver/logic` terms. Each is one
upstream file, positive unless marked. All are ground: no quantifier is
written by this lane; where a fact is universally quantified, it is the
solver's lemma to instantiate.

Sequences (`seq-range-simple1`, `seq-slice-simple1`, `seq-contains-simple1`,
`seq-update-simple1`, `seq-literal-simple2`, `seq-index-simple1`):

```
len(SeqRange(1, 4)) == 3                         ex.5
SeqRange(4, 1) == SeqLit(int)                    ex.3
SeqRange(-4, -1) == SeqLit(int, -4, -3, -2)      ex.4
SeqConcat(SeqRange(1, 4), SeqRange(4, 8)) == SeqRange(1, 8)
SeqDrop(SeqTake(SeqRange(0, 10), n), 0) == SeqRange(0, 10) for n >= 10, n <= -10   slice ex.6
len(SeqDrop(SeqRange(0, 9), 5)) == 4; len(SeqTake(SeqRange(0, 9), 5)) == 5
SeqHas(SeqRange(0, n), x) <==> 0 <= x < n         contains ex.7
SeqUpdate(SeqUpdate(SeqLit(2, 1), 1, 42)) == SeqLit(2, 42)
SeqUpdate(s, i, v) with x1 < x2: xs[x1 := v1][x2 := v2] == xs[x2 := v2][x1 := v1]
SeqAt(SeqLit with key 1000, 100) == 0 and len == 1001   literal-simple2 test5
SeqLen(s) == SeqLen(SeqTake(s, n)) + SeqLen(SeqDrop(s, n)) for 0 <= n <= len
```

`seq-slice-simple1` example11, `xs == xs[:n] ++ xs[n:]` for every `n`, is
an ensures: the lemma above with clamping, instantiated at `n`.

Multisets (`multiset-union-simple1`, `-intersection-simple1`,
`-setminus-simple1`, `-subset-simple1`, `-cardinality-simple1`):
idempotence `m union m == m`; absorption `m intersection m == m`; identity
with the empty multiset; associativity and commutativity of union and of
intersection; `len(m1 union m2) == len(m1) + len(m2)` (an ensures);
`BagSubset(m, m)`, of the empty multiset by any; with literal operands,
counts of union, intersection and difference.

Sets (`set-union-simple1`, `-intersection-simple1`, `-setminus-simple1`,
`-subset-simple1`): the same algebra; and the De Morgan laws of
`set-setminus-simple1` example7, `(s \ (t ∪ u)) == (s \ t) ∩ (s \ u)` and its
dual. `set-cardinality-simple1` example4: `len(s union SetLit(42))`, as an
ensures.

Conversions (`set-convert-simple2`, `multiset-convert-simple2`,
`multiset-convert-simple1`): `SeqToSet(SeqConcat(xs, ys)) ==
SeqToSet(SeqConcat(ys, xs))`; `SeqToBag(SeqConcat(xs, ys)) ==
BagUnion(SeqToBag(xs), SeqToBag(ys))`; `BagToSet(SeqToBag(xs)) ==
SeqToSet(xs)`; `BagCount(SeqToBag(xs), x) == BagCount(SeqToBag(xs ++ xs), x)` is
false, but `SeqToSet(xs ++ xs) == SeqToSet(xs)` holds.

Negative, which must be counterexamples and not unknown
(`multiset-union-fail4`, `-intersection-fail4`, `-setminus-fail4`):
`BagLit(1, 2) ∪ BagLit(2, 3) == BagLit(1, 2, 3)` is false with model
`{1:1, 2:2, 3:1}`.

Options (`options-simple2`, `options-simple3`): the four axioms of
`OptionImpl.scala` as lemmas; `Some(v) != None(elem)`; `Get(Some(v)) == v`.

## 5. Solver: what has a well-definedness check (corrected)

Two access forms, two different answers, both from upstream:

- `get(none)`: **no check.** Gobra lowers `get` to `optGet`, a domain
  function with no precondition; `options-fail1` reads `get(opt)` unguarded
  and fails only at its `assert false`, and `options-fail6` is a plain
  `assert_error`. This lane records none, and the solver lane confirmed that
  an unspecified access never makes `Check` answer Unknown by itself.
- `d[k]`: **a check.** Gobra lowers it to Viper's `MapLookup`, whose
  condition is `k in domain(d)` (`Expressions.scala:298` in Silver). This
  lane had recorded none, which proved `x := d[1]` of an unknown `d`
  (review finding F34). It now records
  `r.defined(s, SetHas(DictKeys(d), k), "map_key_not_contained", at)` before
  the value, as `math-maps-fail1:16` annotates. An update `d[k := v]` is
  `MapUpdate`, which has no condition.

The solver's `DictGet` stays total, as `API.md` says: the access is a value
in every model, and whether it was allowed is this lane's separate query.

## 6. Review, inventory and frontend: the typing-only split

Of the 135 typing-only files and 3 parser-only files, classified by reading each annotated line
(`tmp/lane-collections/annotated-lines.txt`, outside this worktree):

| Annotated error comes from | Files | Owner |
|---|---|---|
| a collection rule of `OPERATIONS.md` | 95 | this lane |
| ghost flow into actual code (`test(b)`, `b = xs[1]`, `n = len(m)`, an `if` condition) | 15 | frontend, ghost separation |
| a ghost type declared without `ghost` (variable, parameter, result, field) | 14 | frontend, ghost separation |
| `==` or `!=` between collections of different element types, or assignment of one to the other | 6 | this lane for `==` (`bin:==`), frontend for assignment |
| Go `map` typing (`maps-fail1`, `maps-fail3`) | 2 | frontend or heap |
| `cap(xs)` on a sequence, `len(n)` on an int | 2 | frontend |
| parser (`xs[1:2:]`, `xs[::]`, `xs[]`) | 3 | frontend parser |

Of the 95 pinned by this lane (`fixtures.json`), by the text of each
annotated line and a hand trace of fourteen against the handlers:

- 90 have their annotated error inside a collection construct, and a handler
  of `raw_coll_typing.go` reports it: a bad element type, a `set` where a
  `seq` is needed, `set(mset(..))`, a key in a set literal, `xs[1:2:3]`,
  `b # xs`, `x elem (xs elem ys)`.
- 5 are `m1 - m2`, `m1 + m2` and `m1 <= m2` on multisets
  (`multiset-setminus-fail5`, `-union-fail5`, `-subset-fail6`). The operand
  types `mset[int]` are this lane's; the error is the frontend's: its
  arithmetic and ordering operators must reject an operand that is not a
  number, as Gobra's `PAdd` and `PLess` do. This lane registers no `bin:-`,
  `bin:+` or `bin:<`, so nothing accepts them; they need that rule to be
  decided rather than refused.

A mechanical count by pattern agrees to within the pattern's coarseness (85
lines with an operator or literal, 10 with an assignment); the five `#` and
slice lines among the ten were read and are this lane's.

**For the inventory lane** (`blockers.json`, `df741de`): it gives all 95 the
owner `frontend` and 23 of them the lanes `collections` alone. The first is
right: no collection rule runs before the shared parser and ghost checker.
Two files it marks as needing `heap` for a plain `index` or `len-cap`
(`seq-index-fail2`, `set-cardinality-fail1`) do not: their annotated error is
this lane's (`xs[2]` with `xs:int`, `len(s)` with `s:int`), reported at
typing, before any lowering.

Every file here also needs the frontend's ghost typing in the same checker,
which is what `LOWERING.md` promises.

**One file is the frontend's arithmetic rule:** `multisets/multiset-multiplicity-fail3`
annotates `ghost n := x # m + y # m` with `x`, `y`, `m` all ghost and of
types `int`, `int`, `mset[int]`. Each `#` is this lane's and gives
`IntT(UntypedConst)` (GhostExprTyping.scala:336), which a ghost declaration
accepts: `ghost n := x # xs` is positive in `seq-multiplicity-simple1`. So the
error is the `+`. `ExprTyping.scala` `intExprWithinTypeBounds` (lines ~507-530)
checks, for an `IntT(UntypedConst)` result, the type the *context* infers
(`getNonInterfaceTypeFromCtxt`) with `assignableWithinBounds`. That is the
frontend's integer typing; this lane does not model it and leaves the file
undecided until the frontend's `bin:+` settles it. No collection rule is
involved.

**`seq-update-fail4`** (`ys = xs[0 = 42]`, `ys: seq[bool]`): the update is well
typed as `seq[int]`; the error is the assignment's. Same rule family as
`multiset-type-fail3`.

**`seq-literal-fail6`** (`seq[int]{1:42, 12}`) mixes keyed and unkeyed
elements and also overlaps at index 1. Gobra reports on that line; which of
the two rules fires is not pinned. This lane reports "cannot mix keyed and
unkeyed elements" there.

## 7. Solver: one line of API.md to correct (review finding F12)

`solver/API.md` tells consumers that Gobra's `s[a:b]` is
`SeqDrop(SeqTake(s, b), a)`. Upstream is `SeqTake(SeqDrop(s, a), b - a)`
(`Desugar.scala:2886-2891`); the two differ for `a < 0` because both clamp.
This lane had the API's form in code and now has upstream's
(`collSliceTerm`, pinned by `TestCollectionsSliceDropsFirst` and
`controls/f12-slice-drops-first.gobra`). Please correct the line, so that no
other lane builds the wrong function.

## 8. Integrator: `fresh` is answered

`collValue.fresh(r, name, s)` is written (`native-parity-next` `d49f688`): one
new constant of the value's sort, named after the variable, stating nothing
about length or members.

## 9. Solver: collValue gives its term (answered)

`collValue` has `term(r *jumpRun) *logic.Term` (INTEGRATION.md section 2);
its field is `t`. `thTerm` reads a collection of this lane through it, and a
Boolean or integer of this lane (`x elem m`, `len(m)`, `x # m`) as the
`sliceBool` or `sliceInt` it is returned as, through the bridge. Inside a
quantifier body this lane makes no constant of its own: literals, ranges,
lenses, concatenations and counts are closed terms or built from the body's
own values; the only `Fresh` is `collValue.fresh`, at a loop head, never in a
quantifier.

## 10. Solver: the value set of a dictionary

`range(m)` is Viper's `MapRange` (`MathematicalMapEncoding.scala:114-116`).
`solver/logic` has `OpDictKeys` and `DictKeys(d)` and no value set, so this
lane types `range(m)` (`form:range of`) and refuses to lower it: undecided,
never a proof. Please add

```go
// DictValues is the finite set of a dictionary's values.
func (b *Builder) DictValues(d *Term) *Term
```

with `d == DictEmpty ==> DictValues(d) == {}` and
`DictValues(DictPut(d, k, v)) == DictValues(d) union {v}` for `d`. The one
corpus file that needs it is `maps/maps-simple1`; `math-maps-simple2` names
`range(m)` in an ensures.

## 11. Types: request 13 is written

`seq(a)` of an array that is a value goes through `collContainer`, which asks the
value for `sequence()` through an interface, so `raw_coll_lower.go` builds with or
without `raw_ty_lower_value.go`. Two differences from the hunks of the request:

- The case is not in `collOperand`. There, `some(a)` would become an option of a
  sequence whose fresh value at a loop head has no length, and a true claim about the
  length could be refuted.
- `set(a)`, `mset(a)`, `x elem a` and `x # a` have the same line, but no program reaches
  it: they are type errors upstream (`GhostExprTyping.scala:168-181, 226-233`) and here
  (`controls/array-type-fail.gobra`).

## 12. Typing review: `seq(m[k])` and `get(m[k])` (answered, T66)

Both are type errors now, as upstream: a lookup has the comma-ok type
`InternalSingleMulti` (`ExprTyping.scala:805-809`), and `seq(x)` and `get(x)` match the
type of `x` without `Single` (`GhostExprTyping.scala:149-152, 207`). Pinned by
`controls/t66-convert-lookup.gobra`.

## 13. Heap: `acc` of a map, and a map in memory

A map is one cell with the map's own reference, whose value is a dictionary (GOMAP.md). The
store takes it as it is. Two functions of `raw_heap_cells.go` do not know the type. In
`heapElemSort`, for a map in a field, an element or a variable declared with `@`:

```go
	case feIsPointer(u), u.Kind == "gomap": // the value of a map is a reference
		return heapRefSort()
```

and at the start of `heapLeavesOf`, for `acc(m)`, also in a predicate:

```go
	if t := feSingle(feTypeOf(r, e)); !feBad(t) && feUnder(t).Kind == "gomap" {
		return collMapLeaf(r, e, s)
	}
```

`collMapLeaf` is in `raw_coll_gomap.go`. Until then `acc(m)` is refused and the files that
need it stay undecided: `controls/gomap-acc-simple.gobra`, `gomap-acc-fail.gobra`,
`maps/maps-simple1`, `maps/maps-fail2`, `issues/000401`, `000659`, `001081`.

## 14. Abstraction: a map in an interface

In `absRun.sortOf`, for `var i interface{} = make(map[int]int)` (`maps/maps-fail2`, test2
and test6). A map is never comparable, which `absComparableType` already says:

```go
	case "pointer", "gomap":
		return heapRefSort(), func(x *logic.Term) any { return heapPointer{ref: HeapRef{t: x}} }, true
```

## 15. Types: a map in an array

`tyLeaves` and `tyBuilt` have `case "pointer"`; `case "pointer", "gomap"` is right for both,
as the value has the same form. No upstream file needs it.

## 16. Integrator: the line of `r.defined` is that of the statement (review S3)

**Written, in `raw_jump_exec.go` only** (not compiled). Viper gives `AssignmentFailed` and
`AssertFailed` the statement as the offending node (`DefaultErrorBackTranslator.scala:114,
134`), so the error is on its first line, wherever the expression is. 278 of the 279
upstream annotations with `assert_error` or `assignment_error` stand before the first line
of a statement; the other one is before an `if` (`hyper_properties/commitment.go`).

`jumpRun.running` is where the innermost running statement starts, and `defined` uses it for
these two sites. The name `from` of my first sketch is taken by a method (`raw_fe_call.go`).
The executor hands on states by calling `next`, so a nested statement does not return before
what follows it runs. `statement` therefore gives `next` the statement around it again, and
the nested one back afterwards.

### Every way to `r.defined` with one of these sites

| Who sets the site | What runs | Place now |
|---|---|---|
| `raw_jump_exec.go`, return, declaration, assignment | the operands | the statement; for `var x = e` the variable `x`, as Gobra has it (`ParseTreeTranslator.scala:806-810`) |
| `demand` with `"assertion"` | an assert, also of a lane that gets the reason as the site: `defined` looks it up in `jumpSites` | the assert |
| `raw_fe_lower.go` makes, several, converted, places; `raw_fe_shared.go`; `raw_heap_lower.go`, `raw_ty_lower.go`, `raw_coll_assign.go`, `raw_coll_gomap.go` | the operands and the place of one assignment | the statement |
| `raw_heap_share.go`, `heapGiveResults` | the write of a shared result at a return | not reached: `heapCheck` with the place of the return, which is right |
| `raw_heap_share.go`, `heapReadResults` | the read of a shared result at the end | **means another place**, the result (`Desugar.scala:697-701`, heap control `share-result`, `forgotten`). It runs inside the return. So the end of the function clears `running` and the given place stays |
| `raw_ty_suchthat.go` | `:|` | not reached: its site is `assign_such_that_error`, and it sets the place itself (V1) |
| `raw_fe_call.go`, a call that is not pure | the arguments | not reached: the site is empty, and `defined` refuses |
| `raw_fe_call.go`, a pure call | the arguments, inside an assignment or an assert | the statement, as in Gobra, where the call is a part of the expression. The clauses of the callee have the site of a contract |
| `raw_flow_defer.go` | the arguments, at the defer; the calls, at the end | statements of their own, each with its place; what follows the last one is the end of the function |
| `raw_flow_range.go` | the value of the range | the variable, as before: the made assignment starts there |
| loops | a body, `Post` and `Init` are statements; a `break` and a `continue` call into the loop, whose `next` gives the outer statement again | the innermost statement |
| conditions, invariants, contracts, `fold`, proofs, tables of lanes that run without a statement | | not reached: other sites, or `running` is not valid |

Not for `if` and `for`: Viper reports the condition there (`IfFailed`, `WhileFailed`;
`seq-index-fail9` has `for` on the annotated line and its first clause two lines above). The
exact place is the start of the condition, and `defined` gets that of the expression. The
lines differ only for a condition over several lines.

### Whoever calls `r.check` or `heapCheck` itself

Not reached, and that is right for each of them:

- The error belongs to an expression, since Gobra asserts it by a function application whose
  source is that expression: `load_error` (whole arrays, `seq(s)`), `precondition_error` of a
  pure call, of a slice expression, of a conversion and of a division,
  `assert_error:key_not_comparable_reason`, `assert_error:repeated_map_key_reason`. For
  `match_error` and `comparison_error` I only read the lanes' code, which gives the match and
  the comparison, and not upstream.
- The caller gives the place of the statement: `heapStoreStmt`, `collMapAssign`, `acc` in an
  assert, `fold`, `unfold`, `go`, calls.
- `make_precondition_error` has the source of the statement in Gobra (`makeStmt.vprMeta`,
  `MapEncoding.scala:205-222`), and `collMapMake` gives that of the expression. The lines
  differ for `m :=` with `make(..)` on the next line. Not changed here.

### Open: statements that the rewriting makes

For `a, b = xs[0],` with `ys[9]` on the next line, `flowRewriter.assignment` makes a
statement for each value (`hold`), which starts at the value. So the error stays on the line
of the value, as before this change. Gobra has the source of the whole assignment
(`Desugar.scala:1717-1733`). The same for `a, b := ..` with `b` on another line, and for an
argument that is held before a call. It needs the place of the original statement in the made
one, for example as `TokPos`, which only the older `raw_heap_scope.go` reads, and not of
made statements. In the annotated upstream files no error is on such a line.

Pinned by `controls/statement-lines-fail.gobra`, `statement-lines-nested-fail.gobra` and the
heap lane's `share-result.gobra`.

## 17. Heap: a read that fails gives a value of its type (review S4)

`heapReadValue` returns `sliceNum(0)` when a check cannot hold. The point is recorded and
would decide, but for a type other than int the caller then finds a value of another form
and stops the run, so the function ends undecided. `seq(*p)` where nothing is held
(`arrays/array-convert-fail7`) is such a case, and so is `q := *pp` for a `**int`. In the
loop over the leaves, go on instead, as `collIndexValue` does since F36:

```go
		if r.err != nil {
			return sliceNum(0)
		}
		cells[c.path] = v
```

in place of `if !ok || r.err != nil {`. `v` is there also when nothing is held: `ReadTerm`
ends in a new constant, and the state knows from the failed check that the path is over. `ok`
of the two calls is then unused: `s, _ =`. Pinned by
`controls/array-seq-nothing-held-fail.gobra`.

## 18. Solver: `thLosesType` and what is inside structs and slices (P28)

Since `raw_coll_element.go`, a collection may have structs and slices as elements, so a
bound `seq[Box]` with `type Box struct { p *S }` is a constant, and so is a bound
`seq[[]S]`. `thLosesType` does not look into either and lets both through. In Gobra they have
the sort of `S` in them; here a `seq` of a struct with a `*T` has the same sort, and P28
is back. Please add

```go
	case "struct":
		for _, f := range u.Fields {
			if thLosesType(c, f.Type, seen) {
				return true
			}
		}
	case "slice", "ghostslice": // of arrays of the sort of a shared element
		e := feUnder(feSingle(u.Elem))
		return feBad(e) || e.Kind == "array" || e.Kind == "struct"
	case "array":
		return true
```

Until then `collFreshValue` gives such a constant a definition that says nothing, and
`thBound` refuses a constant with a definition. With the hunk, `collLosesType` and those
three lines can go. Two struct types with fields of the same sorts share a sort in
Gobra as well. Pinned by `controls/elements-other-struct-fail.gobra`.
