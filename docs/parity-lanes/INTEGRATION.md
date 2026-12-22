# Integration decisions

By the integrator. Where a lane's document differs, this one holds. Written
against `frontend/LOWERING.md` (`86ff7b4`), `solver/API.md` (`6e21d97`) and
`abstraction/SEMANTICS.md` (`6e78fb6`). Nothing here has been compiled.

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

## 3. Loops

A loop with an invariant is refused while the state has a value or a store,
because the executor forgets integers and Booleans only. The rule to come is
Viper's: exhale the invariants, keep what is left as the frame, run the body
from an empty store plus the invariants, and continue from the frame plus the
invariants. It needs from each store an empty form, a join, and forgetting of
written variables. `heap` specifies these in `RESOURCES.md`. A `feStmt` inside a
loop that `loopWrites` does not know is refused.

## 4. Order of a check

`Exhale` takes a conjunction from left to right. Permission is removed from a
working copy, and values are read in the state before the exhale, as in Viper.
Well-definedness obligations are recorded before the value is used. On a
failure the path ends after that one point.

## 5. Errors

A lane reports Gobra's id through the obligation's `Reason` and the table in
`V/gobra_error.go`, which is the integrator's: list new pairs in REQUESTS.md.

## 6. Merging

Lanes merge `native-parity-next` when they need an integrator change. The
integrator merges a lane only after `review` has read it, and nothing is called
working before it has been compiled and tested.
