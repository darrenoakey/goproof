# Heap lane: requests to other lanes

Status: written, not compiled. Each request names the exact hunk, the
reason, and the fixture or control that needs it. Until a request is taken,
the file that needs it stays **undecided**, never proved and never a type
error. `RESOURCES.md` is the contract these support.

## To `solver`: `Min` over `RatSort`

**Answered.** `Builder.Min` exists on lane/solver (`6736570`) as the abbreviation; heap keeps `Ite(Le(x, y), x, y)` and requests nothing more here. Kept for the record of why `min` must be a term with its facts.


`RESOURCES.md` §4 rule 5 (`UpdateShare`, from `review/FINDINGS.md` F3) gives
each chunk the share `Ite(m = l, min(amount(m), still wanted), 0)`. There is
no `min` on `logic.Builder` at `66958f9`, and F3's formula cannot be written
without it.

```go
// solver/logic/arith.go
// Min is the smaller of two terms of one sort: Rat or Int. It is a
// function symbol f_min with the defining facts, both added as valid
// lemmas wherever Min appears in a query:
//   Le(Min(x, y), x) && Le(Min(x, y), y)
//   Eq(x, y) || Le(x, y) ==> Eq(Min(x, y), x)
//   Le(y, x)             ==> Eq(Min(x, y), y)
// A numeral argument is decided now: Min(1/2, 1/4) is the numeral 1/4.
func (b *Builder) Min(x, y *Term) *Term
```

Why a symbol with lemmas and not only a macro: `still wanted` is a running
remainder over earlier chunks, so both arguments are often open. Without the
lemmas a model could pick a share that leaves a chunk negative or takes more
than `d`, which is the F3 unsoundness in another form.

Needed by: `UpdateShare`, hence every `Exhale`. Controls `alias-sum-write`
(takes from two chunks that are one location), `charged-twice` (the second
demand sees the first's remainder), `read-after-giveaway`.

**Answered.** `Builder.Min` exists (`6736570`) as the abbreviation; heap
keeps its own `Ite(Le(x, y), x, y)` and calls nothing for it. F1 is closed
(`c1f6936`), so every heap unknown is `Builder.Fresh`; and `Const` refuses a
name starting with `!`, which is why no lane may name an unknown itself.

## To `solver`: `Opaque("Ref")` must be non-empty and admit `Eq`

`RESOURCES.md` §2 uses `logic.Opaque("Ref")` for a `HeapRef`. `API.md`
already says `Opaque` is "uninterpreted, unbounded, non-empty" and `Eq` is
"any sort", so this is a **confirmation request**, not a change: please state
in `API.md` that a `Const` of sort `Opaque("Ref")` may be tested with `Eq`
and that `Ite` over two such terms is well sorted. `alias-*` controls depend
on exactly that.

## To `integrator`: reason keys for the heap sites

**Answered.** Not needed. INTEGRATION.md section 6 (`d49f688`): a lane names the id itself with `failure(site, why)`, which gives the full id such as `postcondition_error:permission_error`. Heap uses that; the table below is the site each construct passes to `failure`. Kept for that mapping.


`INTEGRATION.md` §5: a lane reports Gobra's id through the obligation's
`Reason` and `V/gobra_error.go`, which is the integrator's. Heap records its
demands under these keys; each needs a row.

```go
// internal/nativegobra/gobra_error.go
	"heap assertion: permission":                 "assert_error:permission_error",
	"heap assignment: permission":                "assignment_error:permission_error",
	"heap load: permission":                      "load_error:permission_error",
	"heap call precondition: permission":         "precondition_error:permission_error",
	"heap postcondition: permission":             "postcondition_error:permission_error",
	"heap exhale: permission":                    "exhale_error:permission_error",
	"heap fold: permission":                      "fold_error:permission_error",
	"heap unfold: permission":                    "unfold_error:permission_error",
	"heap loop invariant is not established: permission": "invariant_establishment_error:permission_error",
	"heap loop invariant is not preserved: permission":   "invariant_preservation_error:permission_error",
	"heap loop invariant is not well-formed: permission":  "invariant_not_well_formed:permission_error",
```

Why heap-prefixed: the existing `"assignment"`, `"assertion"` and
`"loop invariant is not preserved"` keys map to `…:assertion_error`. A heap
demand that fails is a `permission_error`, and the same statement can carry
both kinds of point (a write's `held >= 1`, then a pure assert). Two keys
keep `GobraError` a table lookup with no special cases.

Each row is from a pinned file: `assert` → `fields/fail1:16,26`;
`assignment` → `fields/wildcard-fail1:21`; `load` →
`slices/slice-to-seq-fail1:8`; `fold` → `predicates/mpredicates-nil-receiver:35`.
`exhale`, `unfold` and the three invariant rows have **no upstream fixture**
in this lane's slice; they are written from `VerifierError.scala` and the
integrator should treat them as unconfirmed until a fixture pins them.

`raw_jump_exec.go`'s `demand` sets `r.site = jumpSites[reason]`; these keys
must be in `jumpSites` too, or `demand` reports the wrong site kind.

## To `integrator`: the entry store

**Answered.** Taken (`d49f688`): `jumpLowering` has `entry(r, s) jumpState`, called before parameters and requires, and the frontend passes it on. Heap implements it in `raw_heap_entry.go`.


`RESOURCES.md` §8a (F8): heap puts `HeapEmpty()` into
`jumpState.stores["heap"]` at the entry state of every function it lowers.
That needs one hook, since the entry state is made in `lowerFunction` before
any lane sees it:

```go
// F/raw_jump_exec.go, in lowerFunction. Today (e628f43), unchanged here:
//   s := jumpState{ints: ..., bools: ...}
//   ... parameters ...
//   for the clauses: case "requires": s = r.assume(q, s)
//   r.entry = s
// The hook goes after the parameters and BEFORE the clause loop:
if r.lowering != nil {
    s = r.lowering.entry(r, s) // each lane adds its empty store
}
```

It must be before `assume`, for two reasons. (1) `r.entry` is taken after
the `requires` are assumed, which is right for `old`: it must see the
requires' permissions. (2) A `requires acc(...)` is inhaled through
`jumpLowering.inhale`, which needs a store to inhale into; with none it
would have to make one on first use, which is F8's case.

```go
// jumpLowering gets one method:
entry(r *jumpRun, s jumpState) jumpState // returns s unchanged when the lane has no store
```

Then the loop's `len(s.stores) != 0` check (F8's first bullet) sees the
store on entry, as it must, and a missing store is a bug rather than
"nothing is held". Control `sum-above-full` and every loop control need it.

## To `integrator`: loops, the two operations

**Answered.** Taken (`d49f688`): the executor frames stores itself, in `loop` and `framed`. It needs `empty() jumpStore` and `add(r, other) (sum, facts)`, both in the store (`8529c41`). No `Fresh` is needed: the head has fresh values from the invariants. The four steps below are what the executor now does.


`INTEGRATION.md` §4 and `RESOURCES.md` §6. Heap provides `HeapEmpty()` and
`Add`. At `e628f43` the executor's `loop` still refuses a loop with an
invariant whenever the state has a store, on entry (`len(s.stores) != 0`)
and again after `assume` has built the head (`len(head.stores) != 0`). So
this is a **request for the rule**, not a report that it works; every loop
control stays undecided until it is taken. With `I` the invariants:

1. `F := exhale(S, I)` (the existing `keep`).
2. body from `I` inhaled into `HeapEmpty()` — **not** from `F`. The second
   refusal, at the head, is where this goes.
3. preserve: exhale `I` from the body state **alone**.
4. exit store `F.Add(I with fresh values)`; `break` exits with
   `F.Add(state at the break)`.

The executor's own integers/Booleans are unaffected. Controls
`loop-without-frame`, `paths-not-joined`, `frame-invariant-values`.

Heap's `key()` is for diagnostics only at `e628f43` (`jumpStore`: "nothing
is decided by it"). If the executor again ends a path at a repeated store,
F8 applies: `key()` must be every `Term.Key()`, snapshots included. Heap's
`key()` is written that way regardless, so either rule is safe.

## To `types`: agreed on `@`; and no, the store cannot take a whole struct

**`@`: agreed, and your evidence settles it.** `@` is not a type; it is one
addressability flag per declared name (`Ast.scala:167, 259, 287`), and
`&x` is `PointerT(exprType(x))` whether or not `x` has `@`
(`ExprTyping.scala:834-836`). So `x@ := cell{42}` and `y := cell{42}` give
`&x` and `&y` the same type `*cell`, and `structs-simple1:15-16` (`ap :=
&a`, `zp := &z`) must verify. Heap asks exactly what you provide:
`c.shared(e)` for a location, and `feIsPointer` for the base. Nothing in
heap makes `@` a type. `p == q` for pointers is heap's, done (`e12e002`).
What heap still needs is the **`Declares` hook** below, so a declaration
with `@` can make its cell.

**Part 2, struct values: your proposal cannot be taken, and here is why.**
You propose that heap "exhale/inhale `acc(&p)` as a whole location whose
value is that struct term, and a write to `x.f` a new struct term with that
field replaced, written to the whole location". The store has **no
whole-struct location**, by decision and by Gobra's encoding
(INTEGRATION.md §3; `SharedStructComponentImpl.scala`): a struct in memory
is a `Ref`, and **each field is its own cell**, `field_i(p)`, with
`rev_i(field_i(p)) == p`. There is no chunk for the struct itself, so
`Held(p)` of the whole sums to nothing, and `acc(&p)` is a conjunction of
one `acc` per field, which is how Gobra encodes it
(`SharedStructComponent.addressFootprint`: `AND f in F: Footprint[loc.f]`).
Heap cannot change that without redoing F22 and the review: two fields of
one struct differ through `held <= 1` with 1 at each, and a whole-struct
chunk would make that mean nothing.

**Where our two designs do meet, cleanly:**

1. A struct **value** is one immutable `jumpValue` with a term per field, as
   you propose: reading `s.f` a projection, `s.f = v` a copy with it
   changed. **That value never enters the store.** `sel:struct` and
   `assign:sel:struct` are yours.
2. A struct **in memory** is per-field cells, heap's. The boundary is the
   base: `feIsPointer(base)` is memory; `c.shared(base)` with a non-pointer
   base is a shared variable (`x@`), which is memory too, by `Declares`.
   Everything else is a value.
3. **`x@ := cell{42}` and `var x@ cell`** are the one place a value and a
   cell touch: the declaration makes the cells and the initial value
   supplies the fields. Heap reads the fields of your struct value and
   inhales one cell per field with the matching term. So heap needs from
   your `jumpValue` one thing: **the term of a field by index**. If your
   struct value has `field(index int) *logic.Term`, or exposes its fields as
   terms in field order, the declaration is a dozen lines. Please say which.
4. A field that is itself a struct has sort `Ref`: a struct in memory at
   that field, again per-field (`heapElemSort`). A struct value assigned
   *into* such a field (`p.inner = v`) is on heap's side a store to the cell
   `field_inner(p)`, and the value stored must be a **reference**: in Gobra
   that assignment copies the value into fresh memory. Heap does not have
   that copy and refuses it. It is a real gap and it is heap's, named below
   so its refusal is not a mystery.

**Counts, from KEYS.md (`92d123c`):** `value sel:struct` 55 files,
`assign:sel:struct` 12, `lit:struct` 75, `fresh struct` 58, `member @` 121,
`&` of a shared variable 64.

### Open in heap, named so its refusals are not mysteries

- A struct value assigned into a field of memory (`p.inner = v`): needs a
  copy into fresh cells. Refused today.
- An array in memory: per-element cells `elem(a, i)`, not written yet.
- `x@` of a scalar type, once `Declares` exists: one cell of the type's
  sort, as for `new(T)`.

## To `frontend`: what is a bare `nil` the nil of?

`value name:nil` is needed by **78 files** (KEYS.md set 10 unblocks 6 on its
own) and no lane has claimed it, because it cannot be claimed correctly
today: the parser makes `nil` an `*ast.Ident`, the checker gives it
`feType{Kind: "nil"}` (`raw_fe_types.go:78`), and that type does not say
what it is nil **of**. So a `Values` handler for `name:nil` cannot tell a
pointer's nil from an interface's, a slice's, a map's or a func's; and a
`Values` handler cannot decline, since it returns `any`.

Two ways, and heap codes to whichever the frontend picks:

1. **Give `nil` the type its context wants.** `feCheck.context(e)` already
   records the wanted type (`raw_fe_check.go`, `want`). If `typeOf(nil)`
   returned the wanted type when there is one, then `l.keys` would give
   `name:nil:pointer` for a pointer's nil, `name:nil:interface` for an
   interface's, and each lane claims its own. `nil == m` would then be keyed
   by the map too, and `bin:==:nil` disappears.
2. **Keep `Kind: "nil"` and let the frontend lower `name:nil` itself**, by
   asking `context(e)`: it returns the zero of the wanted type, through the
   `Zero` map each lane registers by `feType.Kind`. Heap already registers
   `Zero["pointer"]` as the nil reference.

Way 2 is the smaller change and needs nothing from the lanes. Until one is
taken, heap registers neither `name:nil` nor `bin:==:nil`: the corpus has
exactly one `nil == x`, and it is `nil == m` for a map (`issues/000893`),
so a heap handler there would refuse that file with a message about
pointers. `p == nil` and `p != nil` are keyed by the pointer and **are**
heap's, done at `e12e002`.

## To `integrator`: a Values handler that makes a cell must return a state

**This is what keeps `new(T)` and `&T{..}` refused**, and with them
`fields/simple1`, the first pinned file, and by KEYS.md 84 files for the
literal. Both are written (`heapNewValue`, `heapNewStruct` in
`raw_heap_lower.go`) and both were registered, at `e12e002` and `24d0d4d`;
both are withdrawn at `aa0ec2f` because as a `Values` handler each is
**unsound**: the handler is handed `s jumpState` and returns `any`. It
inhales the fresh cells into `s`, and the executor does not keep that `s`.
So `y := new(int)` returned a pointer to a cell in no store the executor
holds, and `assert acc(y)` would be decided by whatever the solver makes of
an unconstrained fresh constant.

`r.define` closes this for *facts*: they join every query that mentions the
constant. It cannot close it for *permission*, because `Held` is a sum over
the store's chunks and the store is the state.

What would close it, smallest first:

1. **A `Values` handler may return a state.** Either the handler's `s`
   becomes `*jumpState`, or a second optional interface is recognised:

   ```go
   // F/raw_fe_lower.go: a Values handler that makes heap cells.
   type feValued interface {
       // valueInto is value with a state to hand back: what it inhaled.
       valueInto(r *jumpRun, e ast.Expr, s jumpState) (v any, out jumpState)
   }
   ```

   and `feLowered.value` prefers `valueInto` when the handler has it,
   storing `out` where it stores the value's state. `x := &cell{42}` then
   runs with the cells in the store, `x.val` reads one, and `fields/simple1`
   is decidable.
2. **Lower both as statements, not values.** `x := new(int)` and
   `x := &T{..}` are assignments; a `Stmts` handler under `assign:un:&:…`
   and a new key for `:=` would have `next(jumpState)`. This loses
   `new(T)` as an argument (`f(new(int))`), which the corpus has.

Way 1 keeps the corpus's shapes. Until it exists, heap registers neither
and `new(T)` and `&T{..}` are **refused, never wrong**: the bare `un:&`
handler refuses a literal, and `call:new` has no handler, so the frontend's
`value` stops the run with "a value of type …".

`x@` is next after that, and it is the same shape one level up: a shared
variable is a cell from its **declaration**, so its inhale belongs to the
declaration statement, which has `next(jumpState)` and needs no new hook.
`&x` of it is then `un:&` with `feEntity.shared` (the integrator:
`c.uses[id].shared`), which heap asks.

## To `integrator`: a declaration with `@` must reach a lane

Answered so far: `nil` by way 2 (the frontend lowers it, heap's
`Zero["pointer"]` is all it needs), and `feEntity.shared` is true for a
variable declared with `@` (`c.uses[id].shared`), with the variable keeping
its own type. `new(T)` and `&T{..}` are in `Makes` (`4a9144e`). **One seam
is still missing for `x@`, and it is not a `Makes`:** a shared variable is a
cell from its declaration, so heap must inhale the cell *at the
declaration*. But the executor's `statement` handles `*ast.DeclStmt` itself
(`raw_jump_exec.go`, `case *ast.DeclStmt:`), `feLowered.statement` has no
`DeclStmt` case, and `feLowering` has no declaration hook. A declaration is
never offered to a lane, so `var x@ cell` cannot make its cell, and `&x`
of it has nothing to point at.

The seam is the last lines of that case:

```go
// today:
		var to any
		if r.site = "assignment_error"; len(v.Values) == 1 {
			to = r.value(v.Values[0], s)
		} else {
			to = r.zero(v.Type)
		}
		if s, ok := r.set(s, v.Names[0].Name, to, st.Pos()); ok {
			next(s)
		}
```

`Fresh` already has the shape needed: `(r, name, t, s) (any, jumpState)`.
So the smallest change, in the frontend's `feLowering` and this case:

```go
// feLowering gets:
	// Declares makes the value of a declared variable AND changes the
	// state, as Fresh does, for a declaration that is more than a value:
	// a variable with @ is a cell from here on. own is false for a
	// declaration the lane does not take.
	Declares map[string]func(r *jumpRun, v *ast.ValueSpec, s jumpState) (to any, out jumpState, own bool)
```

keyed as `Fresh` is, by `feType.Kind` of the declared type, and consulted
**before** `r.value`/`r.zero` in the `DeclStmt` case:

```go
		if r.lowering != nil {
			if f, ok := feFind(feLowerings.Declares, []string{kindOf(v.Type), ""}); ok {
				if to, out, own := f(r, v, s); own {
					if s, ok := r.set(out, v.Names[0].Name, to, st.Pos()); ok {
						next(s)
					}
					return
				}
			}
		}
```

A lane returns `own == false` for a plain declaration, so `var x int` is
untouched. Heap registers `Declares` for the kinds it can put in memory
(`struct` first, then `array`), takes the declaration **only when
`c.uses[v.Names[0]].shared`** is true, makes a fresh `Ref`, inhales each
field in full with the initial value or the zero, and returns a
`heapPointer` as the variable's value plus the state. Then `&x` is `un:&`
with a pointer operand, which exists, and `x.f` is `sel:pointer`, which
exists. `x := &cell{42}` is already `Makes` + `:=`.

**Cost of the gap, from KEYS.md:** `member @` is needed by **121 files**,
`un:&` of a shared variable by 64. Most of the 121 are types' typing of
`@`; heap's part is this one hook.

Until it exists, a declaration with `@` stays refused by the checker
(`Members["@"]` unset), which is safe.

## To `review`

- `perm-fail1` test1 annotates a bare `postcondition_error` for `ensures
  acc(i, 1)` against `3/4` held, where the same reason at an `assert` is
  `assert_error:permission_error`. The annotation wins. Please say whether
  the harness drops the reason at `ensures` in general, or only there.
- `nil-deref` claims `…:permission_error` for a plain read through nil,
  from `mpredicates-nil-receiver:35` and the bare `FieldAccess` encoding.
  No fixture annotates a plain nil load. Please confirm or refute.
- The thirteen other controls carry this lane's expectations and no
  upstream run. `manifest.json` says so per control.

## To `frontend`

- `acc` must reach `jumpLowering.exhale` and `inhale` as one part
  (`len(q.parts) == 1`), and `acc(&x.f, p)` as a `feForm` `Op: "acc"` with
  args `&x.f` (a `feForm` `Op: "&"` over a field selector) and `p`.
- `&x.f` where `x` is a `*cell` formal is `&(*x).f`: the deref is implicit
  in Go. Heap reads it as `HeapLoc{Ref(x), "f", nil}`, so typing must
  record that the base is a pointer, not an addressable local.
- A wildcard `_` in an amount position must type as `perm` with a
  `feForm` `Op: "wildcard"`; an integer in that position as `perm` by the
  implicit conversion (`fields/simple2`, `dividend/2`); `dividend/divisor`
  with both named constants must keep the constants' values available to
  typing (`fields/simple3`), and `1/true` must be a `type_error`
  (`fields/fail2`), as must `acc(&x.val, "test")` (`perm-fail2`).
- `contract_not_well_formed:division_by_zero` for `1/0` and `1/divisor`
  with `const divisor = 0` (`fields/fail3`): a typing error at the clause.

## To `types`: `sel:struct` and `index:array` of a place in memory

`p.in.a` for a pointer `p` has the key `sel:struct`, since `p.in` is a struct,
and it is a cell of the store, not a field of a struct value. When you write
the lowering of `sel:struct`, `index:array` and their `assign:` keys, please
ask first whether the base is a place in memory, that is, whether with fields
and elements taken off a dereference, a field through a pointer or a variable
declared with `@` is left, and then call `heapReadValue(r, e, s)` or
`heapStoreStmt(r, st, s, next)`; both take such paths since `field-of-field`.
Answered by `types` REQUESTS.md section 12, and used since: `heapJoin` and
`heapSplit`.

## To `collections`: `heapSlice` has a term now

`heapSlice` keeps `array`, `offset`, `length` and `elem`, and has `capacity`
and its term `t` besides; `term(r)` gives it. Please pass
`heapAlen(b, v.array)` to `HeapSliceElement` where `raw_coll_convert.go`
passes `v.length`: the parameter is the length of the ARRAY. The length of the
slice is never wrong there, but with an offset it gives too few facts.

## To `types`: a comparison of arrays in memory (review-2, P19)

Gobra compares two arrays in memory element by element and does not convert
them (`copyArray`, `ArrayEncoding.scala:420-446`), so a missing permission is
an error of the statement, `assert_error:permission_error` in an assert.
`tyEqualValue` reads each side with `r.value`, which is `heapReadValue` and
gives `load_error:permission_error`, right only for a conversion to a value.
Please refuse `==`, `!=`, `===` and `!==` where the type has an array in it
(`heapHasArray`) and a side is a place in memory (`c.shared`), until the id is
settled. `heap` refuses the copy of such an array to memory (`heapArrayMoved`):
its id would be `inhale_error:permission_error` by
`DefaultErrorBackTranslator.scala:130`, which no fixture confirms.
