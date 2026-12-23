# Integration decisions

By the integrator. Where a lane's document differs, this one holds. Written
against `frontend/LOWERING.md` (`86ff7b4`), `solver/API.md` (`6e21d97`),
`abstraction/SEMANTICS.md` (`6e78fb6`) and `heap/RESOURCES.md` (`32d33c2`). Nothing here has been compiled.

`LOWERING.md` is accepted as the shared entry point, with these changes.

## 1. Terms are the one language between lanes

A lane's facts and goals are `*logic.Term` from `solver/logic`. Integers and
Booleans keep `sliceInt` and `sliceBool`, so what the present loaders decide does
not change. The bridge is written, in `F/raw_jump_terms.go`:

```go
func (r *jumpRun) logic() *logic.Builder            // one per function
func (r *jumpRun) intTerm(v sliceInt) *logic.Term    // exact
func (r *jumpRun) boolTerm(v sliceBool) *logic.Term  // exact
func (r *jumpRun) termInt(t *logic.Term) sliceInt    // a name, defined as t
func termBool(t *logic.Term) sliceBool               // a condition holding t
```

A query without a term goes to the present procedure. Any other becomes a
`TermQuery` as a whole, in `Obligation.Terms` or `LoopVerification.EntryTerms`.
The prover sends those to `smt.Check` (`V/loops.go`). For an obligation, Holds is proved, Counterexample is refuted and Unknown is undecided.
**The entry is the other way round**: it is asked with `Prove` false, and only
Counterexample shows that `requires` can be met. A condition in neither form, or
in both, is undecided.

A path may contradict itself later, and Gobra proves such a path too. So nothing
checks for it, and **every fact a lane adds must be true in every execution**.

An evaluation returns a value and no state. What it learns about a constant it made
with `Fresh`, such as a value read from the heap, goes to `r.define(c, facts...)` and
joins every query that mentions `c`. What is true in every execution, such as
`rev_i(field_i(p)) == p`, goes to `r.always(facts...)`. **A fact that holds only on the
path must not go to `always`.**

**An expression cannot hand a state on, so an allocation is a statement.** `new(T)`,
`&T{..}` and `make` are lifted out of larger expressions into `tmp := ..` (`flow`, in the
order of calls), run by a handler in `feLowering.Makes` that returns the value and the
state with the new cells, and refused anywhere else (`frontend`). A handler in `Values`
must never create a cell: nothing would hold it.

**A variable declared with `@` is memory.** It keeps its own type. The executor's
variable of that name holds its *reference*, from the declaration on, and never its
value. A place is in such memory if, with every field of a struct and element of an
array taken off, the variable itself is left; a pointer or slice on the way ends that.
For those places `frontend` uses keys of their own, `mem:name`, `mem:sel` and `mem:index`,
for reading, with `assign:` before them for writing and `un:&:mem` for the address, and
`Declares` for the declaration; `heap` registers them. A write to such a place assigns no
variable, so a loop must not give the name a new reference.

The hooks of `frontend/REQUESTS.md` are in `F/raw_jump_exec.go`, with these
differences: the field is `r.lowering`; `jumpLowering` also has `writes`, for
loops; `r.entry` is the state that `old` means; and `LoadGobraPackage` calls the
variable `sharedPackage`, also when the package lane refused only some functions.
**The executor gives a name one variable.** A file in which a local hides another
name must be refused or renamed before it is run.

## 2. State

Not `more map[string]any`, but two typed maps, now in `raw_jump_exec.go`:

```go
values map[string]jumpValue // variables of other types; leave scope as others do
stores map[string]jumpStore // one per lane: "heap", "abs"; never leave scope
type jumpValue interface {
	key() string
	fresh(r *jumpRun, name string, s jumpState) jumpState // name := any value of this type
}
type jumpStore interface {
	key() string
	empty() jumpStore // holds nothing
	add(r *jumpRun, other jumpStore) (sum jumpStore, facts []sliceBool)
}
```

A key names the value in diagnostics only; nothing is decided by it. A lane's store
exists from the function's entry: `entry(r, s)` of `jumpLowering` adds it.
A lane's value also gives its term:
`term(r *jumpRun) *logic.Term`.

## 3. Permissions, aliasing and values

These rules hold where `heap/RESOURCES.md` (`32d33c2`) differs. A store is a list
of chunks: a location or a predicate instance, an amount and a value, all terms.

- **One form for each cell.** A cell is one reference term and the sort of its value;
  there is no separate field name or index. Structs and arrays in memory are
  references too, so every function here is over `Ref`. `&p.f` is `field_i(p)`, with
  `i` the index of the field, and `&a[i]` is `elem(a, i)`, as in Gobra
  (`SharedStructComponentImpl.scala`, `ArraysImpl.scala`). So `*x` and `p.f` are one
  cell when `x == &p.f`. For each such term that is made, these facts are added:
  - `rev_i(field_i(p)) == p`, and `field_i(nil) == nil`;
  - if `a != nil` and `0 <= i < len(a)`: `first(elem(a, i)) == a` and
    `second(elem(a, i)) == i`; if `a == nil`: `elem(a, i) == nil`.

  **`a` is always an array, never a slice.** `s[i]` is
  `elem(sarray(s), soffset(s) + i)`, with the bounds of the array (`SlicesImpl.scala`).
  `s[1]` and `s[1:][0]` are one cell; with the slice itself in `elem`, `first` would
  prove them different. That two fields of one struct differ is not a fact in Gobra
  either: it follows from holding more than 1 in total. A pointer to a struct
  without fields is refused.
- **Held.** What is held at `l` is the sum over all chunks `m` of
  `Ite(m = l, amount(m), 0)`, where `m = l` is equality of terms, not of syntax.
  The same holds for instances, with equality of all arguments. A demand `d` is
  the one obligation `held(l) >= d`; a write needs `held(l) >= 1`.
  Two cells whose values have different sorts are never one cell: `m = l` is then
  false, not an equation. Gobra is finer. It has a field for each *type* of a cell
  (`LeafTypeEncoding.scala`, `ctx.field.field(t)`; `Names.serializeType`), so with
  `type A int` a cell of `A` and one of `int` are never one cell either, though their
  sorts are equal. Here only the sort is kept. That is right as long as nothing
  brings a reference of one type to a cell of another, which is why `thBound` and
  `heapTyped` refuse to bind pointers. They may be relaxed only when a cell has the
  name of its type as well as the sort of its value (`heap/REQUESTS.md`, answers to D1).
- **Facts.** For every location, `held(l) <= 1`, and `held(l) > 0` implies that
  its reference is not nil. Instances have no upper bound.
- **Values.** Two chunks with equal locations and positive amounts have equal
  values: a fact, not something to forget. Which chunks are at `l` depends on
  the path, so removal is by term, not by syntax. A write makes every amount
  `Ite(m = l, 0, amount(m))` and adds a chunk with the new value. An exhale takes
  `Ite(m = l, min(amount(m), what is still wanted), 0)` from each. A chunk is
  dropped only if its amount is the numeral 0. An instance keeps the values of its body;
  giving it up entirely loses them.
- **Amounts.** No amount in a chunk is negative; every rule here rests on that. An
  inhale or exhale therefore returns `0 <= p` among the goals to record. A wildcard
  `0 < c < h` is a fact only once `0 < h` was recorded on the path. It is assumed
  and never checked: nothing proves it of a fresh `c`. An operation therefore
  returns its goals and its facts separately.
- **Nil.** Exhaling `acc` of a nil pointer is a permission error
  (`mpredicates-nil-receiver.gobra:35`).

## 4. Loops

As in Gobra, a loop without an invariant has the invariant `true`. No loop is run
or unrolled, even if its bound is known.

The executor frames the stores, in `loop` and `framed`:

1. Exhale the invariants from the state `S`. What is left is the frame `F`.
2. The body starts from the empty store plus the invariants, **without `F`**.
   Variables the loop writes are fresh. A body that needs a permission the
   invariants do not mention fails.
3. At the end of the body, exhale the invariants from that state alone.
4. After the loop the store is `F` plus what the loop head holds, which is the
   invariants with the values of an arbitrary iteration. If both have a chunk for one location, the rule on values relates
   them. A `break` instead leaves with `F` plus what it held at the break.

A labelled jump or a `return` out of several loops gets back the frame of each.
`return` is a jump to the target with `returns`, which gets the values of the
operands: they are read inside the loop, before a frame comes back. A file with an
early one gets there only through the shared checker.

A `switch` adds no target. In Gobra an unlabelled `break` in a `switch` leaves the
enclosing loop, where Go leaves the switch, so such a `break` is refused (`flow`).

**Where Gobra and Go differ in the value of a return.** Gobra assigns the results
one after the other, so with results `a, b` its `return b, a` gives `b` the new `a`.
A return whose operand names a result assigned before it is left undecided: Go's
meaning would not be Gobra's verdict, and Gobra's would prove wrong programs. The
shared checker refuses it (`flow`).

Adding two stores is for this only. **Two paths that meet are never added**: each
held the permission in a different execution. The executor keeps paths apart.

A `feStmt` inside a loop that `loopWrites` does not know is refused.

## 5. Order of a check

`exhale(r, e, read, s, reason, at)` takes a conjunction from left to right out of
`s`. Values are read in `read`, which has the stores from before the first of the
clauses that are taken out together. An `assert` checks in the same way and then
gives everything back. Well-definedness obligations are recorded before the value is used. On a
failure the path ends after that one point.

## 6. Errors

A lane names Gobra's id itself, with `failure(site, why)` as the reason of its
obligation. `site` is an id such as `fold_error`, or the reason that `exhale` was
given; `why` is the last part, such as `permission_error`. No table is needed.

An expression that may have no value, such as an index or a read, records
`r.defined(s, goal, why, at)` before the value is used. The executor knows the
site: `assignment_error`, `conditional_error`, `for_loop_error`, `assert_error`,
`contract_not_well_formed` or `invariant_not_well_formed`. Where it does not know
one, as in the arguments of a call, the function is left undecided. A lane that
runs a statement of its own sets `r.site` before it evaluates.

**`refute A`** succeeds if `assert A` would fail on some path, and fails with
`refute_error:refutation_true_error` if `A` always holds or no path reaches it
(Viper's `RefutePlugin.scala`). A handler calls `r.refute(q, s)` and goes on with `s`
unchanged. `refutes(fn)` of `jumpLowering` lists every refute statement of the body,
since one that is never reached must fail too. An open point leaves it undecided.

## 7. Recursion

`Function.CycleRule` allows a function in a cycle of calls; its comment in
`F/front.go` says what whoever sets it promises. The prover decides the cycle as a
whole: no member is proved before all are. A cycle with one member without the
mark is undecided. A pure function never gets the mark. The prover checks what it
can see: only a function that the jump executor lowered, in no other form, may be in
a cycle. `Dependencies` must also name what is called in contracts and, for a call
through an interface or a closure, the proofs that the implementations keep the
contract; otherwise the prover cannot see the cycle.

## 8. Merging

Lanes merge `native-parity-next` when they need an integrator change. The
integrator merges a lane only after `review` has read it, except for interfaces
that others must write against, such as `solver/logic`. No verdict counts before
`review` has read what it rests on, and nothing is called working before it has
been compiled and tested.
