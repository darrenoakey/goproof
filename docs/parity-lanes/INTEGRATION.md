# Integration decisions

By the integrator. Where a lane's document differs, this one holds. Written
against `frontend/LOWERING.md` (`86ff7b4`), `solver/API.md` (`6e21d97`),
`abstraction/SEMANTICS.md` (`6e78fb6`) and `heap/RESOURCES.md` (`32d33c2`). Nothing here has been compiled.

`LOWERING.md` is accepted as the shared entry point, with these changes.

## 1. Terms are the one language between lanes

A lane's facts and goals are `*logic.Term` from `solver/logic`. Integers and
Booleans keep `sliceInt` and `sliceBool`, so what the present loaders decide does
not change. The bridge is the integrator's, in `F/raw_jump_terms.go`, written
once `solver/logic` has source:

```go
func (r *jumpRun) logic() *logic.Builder            // one per function
func (r *jumpRun) intTerm(v sliceInt) *logic.Term    // exact
func (r *jumpRun) boolTerm(v sliceBool) *logic.Term  // exact
func (r *jumpRun) termInt(t *logic.Term) sliceInt    // a fresh name, defined as t
func termBool(t *logic.Term) sliceBool               // an atom holding t
```

A query without such an atom goes to the present procedure. Any other query goes
to `smt.Check` as a whole. `Obligation` gets a second form for that; its three
answers map to proved, counterexample and undecided. Entry conditions are
checked too: contradictory assumptions are never reported as a proof.

## 2. State

Not `more map[string]any`, but two typed maps, now in `raw_jump_exec.go`:

```go
values map[string]jumpValue // variables of other types; leave scope as others do
stores map[string]jumpStore // one per lane: "heap", "abs"; never leave scope
type jumpValue interface{ key() string }
type jumpStore interface{ key() string }
```

Equal keys must mean equal in every execution. The executor ends a path when a
loop without an invariant returns to a state it was in, so a key that leaves
something out makes a false proof. A lane's value also gives its term:
`term(r *jumpRun) *logic.Term`.

## 3. Permissions, aliasing and values

These rules hold where `heap/RESOURCES.md` (`32d33c2`) differs. A store is a list
of chunks: a location or a predicate instance, an amount and a value, all terms.

- **Held.** What is held at `l` is the sum over all chunks `m` of
  `Ite(m = l, amount(m), 0)`, where `m = l` is equality of terms, not of syntax.
  The same holds for instances, with equality of all arguments. A demand `d` is
  the one obligation `held(l) >= d`; a write needs `held(l) >= 1`.
- **Facts.** For every location, `held(l) <= 1`, and `held(l) > 0` implies that
  its reference is not nil. Instances have no upper bound.
- **Values.** Two chunks with equal locations and positive amounts have equal
  values: a fact, not something to forget. A write removes every chunk equal to
  `l` and adds one with the new value. An instance keeps the values of its body;
  giving it up entirely loses them.
- **Nil.** Exhaling `acc` of a nil pointer is a permission error
  (`mpredicates-nil-receiver.gobra:35`).

## 4. Loops

A loop with an invariant is refused while the state has a value or a store,
because the executor forgets integers and Booleans only. The rule to come:

1. Exhale the invariants from the state `S`. What is left is the frame `F`.
2. The body starts from the empty store plus the invariants, **without `F`**.
   Variables the loop writes are fresh. A body that needs a permission the
   invariants do not mention fails.
3. At the end of the body, exhale the invariants from that state alone.
4. After the loop the store is `F` plus the invariants, inhaled with fresh
   values. If both have a chunk for one location, the rule on values relates
   them. A `break` instead leaves with `F` plus what it held at the break.

Adding two stores is for this only. **Two paths that meet are never added**: each
held the permission in a different execution. The executor keeps paths apart.

A `feStmt` inside a loop that `loopWrites` does not know is refused.

## 5. Order of a check

`Exhale` takes a conjunction from left to right. Permission is removed from a
working copy, and values are read in the state before the exhale, as in Viper.
Well-definedness obligations are recorded before the value is used. On a
failure the path ends after that one point.

## 6. Errors

A lane reports Gobra's id through the obligation's `Reason` and the table in
`V/gobra_error.go`, which is the integrator's: list new pairs in REQUESTS.md.

## 7. Merging

Lanes merge `native-parity-next` when they need an integrator change. The
integrator merges a lane only after `review` has read it, and nothing is called
working before it has been compiled and tested.
