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
