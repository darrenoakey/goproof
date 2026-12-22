# Heap resources: the interface the other lanes code against

**Status: written, not compiled.** Nothing here has run. Every signature is
this lane's commitment, kept exactly in `F/raw_heap_*.go` after the hold.
Where a signature differs from `../INTEGRATION.md` (`60ab695`),
`../frontend/LOWERING.md` (`86ff7b4`) or `../solver/API.md` (`6e21d97`),
those hold and this page is wrong: tell this lane.

Semantics are read from upstream `d2c5af5` `src/main/scala/viper/gobra`:
`frontend/Desugar.scala`; `translator/encodings/combinators/{LeafTypeEncoding,
TypeEncoding}.scala`, `typeless/MemoryEncoding.scala`,
`structs/SharedStructComponent.scala`, `preds/PredEncoding.scala`;
`reporting/{VerifierError,DefaultErrorBackTranslator}.scala`. Earlier finished
work is reused, not redone: `docs/parity-permissions`, `72390f7`
(per-field accounting and havoc), `V/heap/amount.go`.

Package `front`, files `raw_heap_*.go`. `heap` owns amounts, locations and
access; `abstraction` owns what a predicate means and uses §7.

## 1. Amounts

A permission amount is an exact rational plus an unknown positive part.

```go
// raw_heap_amount.go
type HeapAmount struct { // immutable
	r    *logic.Term // RatSort term: Σ coeff·param + const; nil only for the wildcard
	wild bool
}

func HeapFull() HeapAmount                            // 1, writePerm
func HeapNone() HeapAmount                            // 0, noPerm
func HeapFraction(b *logic.Builder, n, d int64) HeapAmount // n/d as a closed term
func HeapOfTerm(t *logic.Term) (HeapAmount, error)    // a RatSort term from typing; error if the sort is wrong
func HeapWildcard() HeapAmount                        // `_`: unknown positive part, no number

func (a HeapAmount) Term() *logic.Term                // the exact part; for a wildcard, its lower bound (see below)
func (a HeapAmount) IsZero() bool
func (a HeapAmount) IsPositive() bool                 // exact > 0, or wild
func (a HeapAmount) IsFull() bool                     // exact == 1 and not wild, decided syntactically
func (a HeapAmount) Add(b HeapAmount) HeapAmount      // terms added; wild if either is
func (a HeapAmount) Sub(d HeapAmount) HeapAmount      // what is left after giving away d (§4 rule 3)
func (a HeapAmount) String() string
```

- An amount that mentions a ghost `perm` parameter is a **linear term over
  `RatSort`** (`p`, `p/2`, `1/2 + q`), exactly what the solver lane defines.
  `heap` never evaluates it; comparisons of open amounts are obligations
  (§4, `REQUESTS.md`).
- `HeapFraction(n, 0)` is **not** an amount and not an error value: typing
  reports `contract_not_well_formed:division_by_zero` at the clause before an
  amount exists. `HeapFraction` must not be called with `d == 0`; doing so
  panics, which is a bug in this lane.
- **Closed amounts are decided now; open ones are obligations.**
  `closed := a.wild == false && len(params) == 0`. For a closed amount,
  `IsPositive`, `IsFull` and `Covers` are exact over the rationals. For an
  open amount they return `false`, and the caller must discharge the
  obligation instead (§4).
- A wildcard's `Term()` is a fresh `RatSort` constant `c` with the fact
  `0 < c` recorded where the wildcard was inhaled; `Sub` of an exact `d` from
  a wildcard leaves `{exact: 0, wild: true}`, an unknown remainder of which
  nothing of known size is left. This is `72390f7`'s rule and upstream
  `fields/wildcard-simple2`.

```go
// Covers: can d be taken from a? Decided only for closed a and d.
func (a HeapAmount) Covers(d HeapAmount) bool
// Possible: may one location hold this much at all? Closed only; false for open.
func (a HeapAmount) Possible() bool // exact < 1, or exact == 1 and not wild
```

`Covers` follows `guard.PermissionCovers`: an exact `d` is covered iff
`a.exact >= d.exact`; a wildcard `d` is covered iff `a.IsPositive()`. So `1/2`
covers `_`, and `_` never covers `1/2`. **Named resources have no `Possible`**
(§7): upstream predicate instances are unbounded.

## 2. Locations and the store

```go
// raw_heap_loc.go
type HeapRef struct { // immutable: a pointer value as a term
	t *logic.Term // Opaque sort (Ref) when the solver lane has it; else an IntSort cell id
}
func HeapNilRef() HeapRef
func (r HeapRef) Term() *logic.Term
func (r HeapRef) IsNil() bool // syntactic nil only; `p == nil` for a formal is an obligation

type HeapLoc struct { // immutable; one addressable cell. Equality: all three fields equal.
	Ref   HeapRef
	Field string    // "" for *p and a[i]; a field name for p.f
	Index *logic.Term // nil, or an IntSort term for a[i]
}

// HeapStore is the heap lane's jumpStore under key "heap". Immutable: every
// operation returns a new *HeapStore; none mutates.
type HeapStore struct { /* unexported */ }
func (s *HeapStore) key() string // every location, named resource, value symbol and havoc, in a canonical order
```

Aliasing is not a property of a `HeapLoc`. Two formals may be the same cell,
so `p` and `q` are distinct `HeapLoc`s with `Ref` terms that the solver may
prove equal. `HeapStore` keeps one entry per syntactic `HeapLoc` and records,
per exhale, the obligation `ref_a != ref_b ==> held_a >= d` **for each pair
that may alias**. That is the existing engine's per-layout enumeration,
expressed as solver obligations instead of a fixed partition, so it is not
limited to three pointers.

## 3. Holding, inhaling, exhaling

Each returns the new store. A failure carries the Gobra id (§6); nothing is
mutated on failure.

```go
// raw_heap_store.go

// Hold is what the store currently holds at loc. A location never mentioned
// holds HeapNone().
func (s *HeapStore) Hold(loc HeapLoc) HeapAmount

// Value is the value term at loc, for a read. ok is false when the value is
// not known (permission was lost and never re-established): the read is then
// a permission failure at Load, never a made-up constant.
func (s *HeapStore) Value(loc HeapLoc) (t *logic.Term, ok bool)

// Inhale adds amount to loc and, if the amount is positive, sets its value
// to v (a nil v keeps the current value; a fresh havoc symbol when there is
// none). Total: it never fails. What requires, inhale, fold, allocation and
// a callee's ensures acc do.
func (s *HeapStore) Inhale(loc HeapLoc, amount HeapAmount, v *logic.Term) *HeapStore

// Exhale removes amount from loc, in the order of §4. On failure it returns
// the store unchanged and a failure whose GobraID is set from site. The
// caller records it with r.check / r.stop. What ensures, exhale, unfold and
// a call's requires do.
func (s *HeapStore) Exhale(loc HeapLoc, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)

// Split takes amount out of loc and returns it as a resource to hand on.
// It is Exhale followed by wrapping; it fails as Exhale does.
func (s *HeapStore) Split(loc HeapLoc, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapResource, *HeapFailure)

// Join puts a resource back: Inhale of its amount at its location, keeping
// the current value (a value is never restored by a join, §5).
func (s *HeapStore) Join(r *HeapResource) *HeapStore

type HeapResource struct { /* opaque */ }
func (r *HeapResource) Loc() HeapLoc
func (r *HeapResource) Amount() HeapAmount

// Checked reports whether every location's total is Possible. A store with
// a location over full permission is inconsistent (§8): nothing proved from
// it counts and no refutation from it is a witness.
func (s *HeapStore) Checked() (ok bool, at HeapLoc)
```

### Through the frontend's registry

The `Inhale` and `Exhale` of `LOWERING.md` are what `heap` registers for
`acc`. The executor hands each conjunct from left to right; `heap` does the
rest.

```go
// raw_heap_lower.go — registered by feAddLowering("heap", ...) for the keys
// "call:acc", "form:&" (address), "sel:field", "index:array", "index:slice",
// "star:deref", "lit:pointer" (new / &T{}), "stmt:acc".
Inhale: map[string]func(r *jumpRun, e ast.Expr, s jumpState) jumpState
Exhale: map[string]func(r *jumpRun, e ast.Expr, s jumpState, reason string, at token.Position) (jumpState, bool)
```

- `acc(&x.f, p)` exhales `Exhale(HeapLoc{ref(x), "f", nil}, p, site, at)`.
  `acc(&x.f)` is `p = 1`. `acc(p)` for a pointer formal is `acc(&*p)`.
- The `reason` string the integrator passes is the `V/gobra_error.go` key for
  the site (`"assertion: acc requires positive permission"`); `heap` records
  the obligation under exactly that reason, so the table stays the
  integrator's. New pairs are listed in `REQUESTS.md`.
- `Values["call:acc"]` does not exist: `acc` is never a Boolean value. An
  `acc` in a place the executor does not route through `Exhale`/`Inhale` is
  refused by typing.

## 4. Exhale: the exact rule, in this order

For `Exhale(loc, d)` at site `S`:

1. **Well-formedness of `d`** was checked by typing (`p >= 0`; a possibly
   negative amount is `contract_not_well_formed:negative_permission_error` at
   the clause, `HeapSiteContract`). Not repeated here.
2. **Nil.** Obligation `!loc.Ref.IsNil()` under the path's facts, reason
   `S.nil` of §6. A failure ends the path with `…:assertion_error`.
   Upstream: `Deref` of a shared location asserts `null != Ref` before any
   permission is looked at.
3. **Permission.** For closed `d` and a closed held amount: `Covers`. For
   every open amount, or every other location `m` whose `Ref` may equal
   `loc.Ref` (same `Field`, equal `Index`), the obligation is
   `ref_loc == ref_m ==> held_m_after >= d`, reason `S.perm`. Permission is
   removed from a **working copy** left to right, so a second demand on the
   same cell sees the first's remainder: `acc(x,1/2) && acc(x,1/2)` from a
   full `x` succeeds and leaves nothing (`fields-fail1`).
4. **Havoc.** When the remainder is not positive, the value becomes a fresh
   symbol (§5). A remainder that is a wildcard stays positive.

`Exhale(HeapNone())` succeeds and havocs nothing: `acc(x, noPerm)` is `true`.
`Exhale(_)` from exactly `0` fails permission (`wildcard-fail1` is the write
case). **A write needs `IsFull` or the obligation `held == 1`**, because
upstream's shared assignment is `exhale Footprint[loc](FullPerm)` with
`AssignmentError`: `_` never allows a write, and neither does a full amount
inhaled after the value was havocked.

## 5. What is havocked when permission is lost

`72390f7`, which is Silicon's executor semantics:

- A value is known **only while some permission is held**. An exhale that
  leaves `!IsPositive()` replaces the value by a fresh unconstrained symbol
  `$heap-havoc-N`. A later inhale does **not** restore it: `fields-fail1`
  reads `x.val` after two calls taking `1/2` each and fails
  `permission_error`; getting permission back never gives back the value.
- **Read**: `IsPositive()` suffices (`1/2`, `1/4`, `_`). **Write**: full.
- **A wildcard keeps reading across a havoc**, and what it reads is the havoc
  symbol: `wildcard-simple2` keeps `x.val == 42` over a loop only because the
  invariant re-states it.
- **Fold** havocs nothing (it exhales body locations *to* the instance, whose
  value it keeps in the named resource's snapshot, §7). **Unfold** havocs
  only what its exhale of the instance lost.
- **A modular call** havocs each location whose kept amount is not positive,
  *before* the callee's pure ensures are assumed, and inhales the callee's
  `ensures acc` after. Old-state values are captured before the havoc (§9).
- **A loop with invariants** havocs what §10's `Forget` says, never more.
- Countermodels print havoc symbols as `$heap-havoc-N (module summary, not
  concrete execution)`; they are never a concrete witness.

## 6. What a failed exhale reports

The Gobra id is `<localId of the site>:<reason id>`, from
`VerifierError.id = (localId :: reasons.map(_.id)).mkString(":")` and
`DefaultErrorBackTranslator` (`InsufficientPermission` → `permission_error`,
`AssertionFalse` → `assertion_error`).

```go
// raw_heap_failure.go
type HeapSite uint8
const (
	HeapSiteAssert HeapSite = iota + 1 // assert, and the assert of an rvalue read
	HeapSiteAssign                     // *p = v, p.f = v, a[i] = v
	HeapSiteLoad                       // *p, p.f, a[i] as an rvalue
	HeapSitePre                        // a call's requires, at the call
	HeapSitePost                       // ensures, at the function
	HeapSiteExhaleStmt                 // exhale (...)
	HeapSiteFold
	HeapSiteUnfold
	HeapSiteInvariant                  // loop invariant: well-formed, established, preserved
)
type HeapSitePhase uint8
const (
	HeapPhaseNil        HeapSitePhase = iota + 1 // the nil check failed
	HeapPhasePermission                          // not enough held
)
type HeapFailure struct {
	Site   HeapSite
	Phase  HeapSitePhase
	At     token.Position
	Held   HeapAmount
	Wanted HeapAmount
}
// GobraID is what upstream prints, or "" for a combination it never reports.
func (f *HeapFailure) GobraID() string
// Reason is the V/gobra_error.go key the obligation was recorded under.
func (f *HeapFailure) Reason() string
```

| Site | localId | `Phase == Permission` | `Phase == Nil` |
|---|---|---|---|
| `Assign` | `assignment_error` | `assignment_error:permission_error` | `assignment_error:assertion_error` |
| `Load` | `load_error` | `load_error:permission_error` | `load_error:assertion_error` |
| `Assert` | `assert_error` | `assert_error:permission_error` | `assert_error:assertion_error` |
| `Pre` | `precondition_error` | `precondition_error:permission_error` | `precondition_error:assertion_error` |
| `Post` | `postcondition_error` | `postcondition_error:permission_error`* | `postcondition_error:assertion_error` |
| `ExhaleStmt` | `exhale_error` | `exhale_error:permission_error` | `exhale_error:assertion_error` |
| `Fold` | `fold_error` | `fold_error:permission_error` | `fold_error:assertion_error` |
| `Unfold` | `unfold_error` | `unfold_error:permission_error` | — |
| `Invariant` | `invariant_not_well_formed` / `invariant_establishment_error` / `invariant_preservation_error` | `…:permission_error` | `…:assertion_error` |

\* The corpus is inconsistent here: `perm-fail1` test1 annotates a bare
`postcondition_error` for `ensures acc(i, 1)` against `3/4` held, while
`fields-fail1` and `wildcard-simple1` annotate `assert_error:permission_error`
for the same reason at an `assert`. **The annotation wins**: for `Post` the
reason is dropped only when the fixture's annotation says so; `GobraID`
returns the full id and the review lane compares against the annotation. If a
fixture disagrees, `REQUESTS.md` records it for `review`.

Deciding fixtures: `fields-fail1` line 33 `assert false` is
`assert_error:assertion_error`; line 16, after permission is gone, is
`assert_error:permission_error`. A nil dereference is always
`…:assertion_error`, never `…:permission_error`. A **pure** false clause is
`…:assertion_error`. A contract amount that divides by zero is
`contract_not_well_formed:division_by_zero` at the clause (line exact,
column not); a Boolean operand is a `type_error` (`fields-fail2`); these come
from typing, never from `HeapFailure`.

## 7. Opaque named resources (predicate instances)

The same accounting under a different key. `abstraction` builds the key and
owns what it means; `heap` never looks inside.

```go
// raw_heap_named.go
type HeapNamed struct { // immutable; equality: name and syntactically equal args
	Name string
	Args []*logic.Term
}
func (s *HeapStore) HoldNamed(n HeapNamed) HeapAmount
func (s *HeapStore) InhaleNamed(n HeapNamed, amount HeapAmount, body *HeapSnapshot) *HeapStore
func (s *HeapStore) ExhaleNamed(n HeapNamed, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)
func (s *HeapStore) SplitNamed(n HeapNamed, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapResource, *HeapFailure)
func (s *HeapStore) JoinNamed(r *HeapResource) *HeapResource
```

- `fold acc(P(e), p)`: abstraction exhales the body's locations, each with
  amount `p·(body amount)` at `HeapSiteFold`; then `InhaleNamed(P(e), p,
  snapshot-of-those-values)`. `unfold` is the reverse: `ExhaleNamed` at
  `HeapSiteUnfold`, then inhale each body location with its snapshot value.
  A value is restored by an unfold **only** from the instance's snapshot,
  which is why fold-then-unfold with some instance held throughout gives back
  the same cell values, and with all of it given up gives only the body's
  own facts (`abstraction/SEMANTICS.md`, "Facts survive in a held instance").
- **No upper bound.** `Checked` ignores named resources: folding twice
  succeeds when the body holds no permission and leaves two instances
  (`SEMANTICS.md`, "Instances have no upper bound").
- `P(x)` and `P(y)` are one instance when `x == y`. `HeapNamed` equality is
  syntactic; the obligation `x == y ==> same key` is abstraction's to
  record (it knows the args' sorts). `heap` treats distinct keys as distinct.
- A named resource and a location never mix: the parameter types differ.

## 8. Inconsistent stores

`Inhale` past `Possible` is recorded, never truncated. `Checked` then fails
at that location. From such a store no goal is proved (a contradiction proves
everything), a refutation is not a counterexample, and the function is
`unknown` with the heap's infeasible-entry flag set, as
`Outcome.InfeasiblePureEntry` does for pure entries. An unsatisfiable
`requires` is reported by the integrator's entry check
(`INTEGRATION.md` §1), not by `heap`.

## 9. Old and labelled states

```go
// raw_heap_old.go
type HeapSnapshot struct { /* immutable: per location, its value term if it was readable; per named key, its body snapshot */ }

// Label captures the current values of every location and named resource that
// is held with positive amount. The executor takes one at function entry (the
// implicit label that `old` means in a postcondition), at `label L:`, and at
// a loop head before its havoc.
func (s *HeapStore) Label() *HeapSnapshot

// Old reads loc's value as the snapshot saw it. ok is false when loc was not
// readable then: `old(e)` needs permission from the requires only, so the
// check is against the snapshot's amounts, not the current ones.
func (o *HeapSnapshot) Old(loc HeapLoc) (t *logic.Term, ok bool)
func (o *HeapSnapshot) OldNamed(n HeapNamed) (body *HeapSnapshot, held bool)

// ReadOld is the rvalue `old(*p)` / `old(p.f)`: it records the nil and
// permission obligations of the snapshot's state under reason, then gives
// the term. The integrator's executor calls it for the feForm "old".
func (s *HeapStore) ReadOld(o *HeapSnapshot, loc HeapLoc, reason string, at token.Position) (*logic.Term, *HeapFailure)
```

Upstream desugars `old` in a postcondition to `LabeledOld(fresh, e)` with the
label placed before the proof body (`Desugar.functionMemberOrLitD`), so `old`
in `ensures` always means function entry, also inside a loop's invariant.
`old[L](e)` reads the snapshot taken at `label L:`. `old` in a `requires` is
a `type_error` upstream; typing refuses it. A snapshot copies no amounts
forward: after `Exhale` to zero, `Old` still gives the entry value if entry
permission was positive, and the current `Hold` is unchanged.

## 10. Loops with invariants: empty, join, forget

`INTEGRATION.md` §3. Viper's rule: exhale the invariants, keep what is left
as the **frame**, run the body from an **empty** store plus the invariants,
and continue from the **frame plus the invariants**. The executor calls these
three; each is pure and total.

```go
// raw_heap_loop.go

// HeapEmpty is the store holding nothing, every value unknown.
func HeapEmpty() *HeapStore

// Join returns a store that holds, at each location, the amounts both hold
// (summed), and knows a value only where both know it and the two agree.
// Used for two purposes by the executor:
//   - frame ⊔ invariants at the head, and at every exit;
//   - two paths of the body that meet.
// Locations or named keys present in one and absent in the other keep the
// one amount and lose the value.
func (s *HeapStore) Join(t *HeapStore) *HeapStore

// Forget returns the store for the head of a loop whose condition and body
// may assign the variables in written (by name, as loopWrites gives them)
// and may write the locations in locs. For every location whose Ref, Field
// base or Index is a written variable, the amount is kept and the value
// becomes a fresh havoc symbol; every other location is unchanged. Named
// resources are unchanged. Amounts are never forgotten: only what a write
// can change is a value.
func (s *HeapStore) Forget(written map[string]bool, locs []HeapLoc) *HeapStore
```

Exact meaning, with `F` the frame (the entry store after exhaling the
invariants), `I` the invariants inhaled into `HeapEmpty()`, `H` the head
state, `B` a body exit state:

1. **Establish.** `F, fail := S.Exhale(invariants…)`; a failure is
   `invariant_establishment_error` at the invariant.
2. **Head.** `H = F.Join(I)`, then `H = H.Forget(loopWrites(x), locations the
   body writes)`. `Forget` happens *after* the join, so an invariant's
   `acc(&x.val, _) && x.val == 42` keeps the value 42 at the head: `I`
   knows `x.val == 42`, `F` either knows 42 too or has lost permission, and
   the join knows the value where both agree. This is `wildcard-simple2`:
   the invariant re-states the value, so the loop keeps it.
3. **Body.** Runs from `H` with the condition known. Its exits are `B`.
4. **Preserve.** `B.Join(HeapEmpty().Inhale(invariants))` must cover the
   invariants: the executor exhales them from `B` and the failure is
   `invariant_preservation_error`.
5. **Continue.** The exit state is `F.Join(I)`, not `B`: what the body
   gained beyond the frame is dropped, what the frame kept is back. `B`'s
   values for frame locations are *not* taken, which is why a caller after
   the loop knows a value only through the invariant.

`Join` is the only place where two stores meet, and it is **sound by
construction for values**: it never invents a value a side did not know, and
when the two sides disagree it forgets. It is *incomplete* for amounts: two
paths holding `1/2` of the same cell each give `1` after the join, which is
what Viper's join does; and two paths where one holds `_` and the other `1/2`
give `1/2 + _`, which no write can use, as upstream.

## 11. What consumers must do

- **Prove per layout** is no longer the consumer's job: `HeapStore` records
  the aliasing obligations itself (§2). A consumer never enumerates layouts.
- **Exhale a callee's requires in source order**, once per actual, from a
  working copy. Two actuals that alias are charged twice, and the second
  demand's obligation sees the first's remainder.
- **A `HeapFailure` at `Pre` refutes the caller** even when the callee is
  itself refuted, and the caller is proved again without the callee's pure
  ensures (`Function.WithoutEnsures`).
- **Never inhale a callee's `ensures acc` before havocking the given-away
  locations**, and never more than was transferred.
- **Never substitute a constant for `Value(loc)` when `ok` is false.**
- **Never use `Term()` of a wildcard to decide anything**: it is for the
  solver's benefit under its recorded `0 < c` fact, and for printing.
- **`key()` must leave nothing out.** The executor ends a path when a state
  repeats, so a key that omits a location, a havoc symbol or a named key
  makes a false proof. `raw_heap_loop_test.go` pins this with two stores
  that differ in one havoc symbol and must have different keys.

## 12. Lowering to the solver

The store's obligations are `*logic.Term` over `RatSort` and `Opaque` refs,
sent through `smt.Check` whole (`INTEGRATION.md` §1). The exact obligations
`heap` generates, each from a named fixture, are in `REQUESTS.md`.
