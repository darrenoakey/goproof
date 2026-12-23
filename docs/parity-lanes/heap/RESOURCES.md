# Heap resources: the interface the other lanes code against

**Status: written, not compiled.** Nothing here has run. Every signature is
this lane's commitment, kept exactly in `F/raw_heap_*.go` after the hold.
Where a rule differs from `../INTEGRATION.md` (`46e58d9`, §3 and §4),
`../frontend/LOWERING.md` (`86ff7b4`) or `../solver/API.md` (`6e21d97`),
those hold and this page is wrong: tell this lane. This revision follows
§3 and §4 and `../review/FINDINGS.md` (`fc9dcaa`): the five rules of
`32d33c2` that would have proved false programs are corrected, each marked
**[corrected]** and pinned by a control in §13; F3 and F8 are marked
**[F3]**, **[F8]**.

The bridge exists (`46e58d9`): `F/raw_jump_terms.go` gives `r.logic()`,
`termBool`, and the solver's `b.Rat`, `b.Add`, `b.Sub`, `b.Le`, `b.Ite`,
`b.Eq`, `b.Implies`, `b.Const`, which are all this store uses. A permission
demand is `r.check(s, termBool(b.Le(d, held)), reason, at)` with `held` the
§3 sum.

Semantics are read from upstream `d2c5af5` `src/main/scala/viper/gobra`:
`frontend/Desugar.scala`; `translator/encodings/combinators/{LeafTypeEncoding,
TypeEncoding}.scala`, `typeless/MemoryEncoding.scala`,
`structs/SharedStructComponent.scala`, `preds/PredEncoding.scala`;
`reporting/{VerifierError,DefaultErrorBackTranslator}.scala`. Earlier finished
work is reused, not redone: `docs/parity-permissions`, `72390f7`,
`V/heap/amount.go`.

Package `front`, files `raw_heap_*.go`. `heap` owns amounts, locations,
chunks and the loop operations. `abstraction` owns what a predicate means
and builds its own chunks (§7).

## 1. Amounts

A permission amount is an exact rational plus an unknown positive part.

```go
// raw_heap_amount.go
type HeapAmount struct { // immutable
	t    *logic.Term // RatSort term: the exact part
	wild *logic.Term // RatSort constant for `_`: nil when there is no wildcard part
}

func HeapFull() HeapAmount                                 // 1, writePerm
func HeapNone() HeapAmount                                 // 0, noPerm
func HeapFraction(b *logic.Builder, n, d int64) HeapAmount // n/d, a closed term; d must not be 0
func HeapOfTerm(t *logic.Term) (HeapAmount, error)         // a RatSort term from typing; error on the wrong sort

// HeapWildcardPart is `_` taken from a location that holds h: a fresh
// RatSort constant c with the fact 0 < c < h recorded where it is created.
// h is the amount held before the wildcard was taken, so the remainder is
// known to be h - c > 0 only when h has a positive exact part. [corrected]
func HeapWildcardPart(b *logic.Builder, h HeapAmount) (HeapAmount, *logic.Term /* the fact 0 < c < h */)

func (a HeapAmount) Term() *logic.Term  // the whole amount as one RatSort term (exact + wild)
func (a HeapAmount) IsZero() bool       // decided only when closed
func (a HeapAmount) IsPositive() bool   // decided only when closed
func (a HeapAmount) IsFull() bool       // decided only when closed
func (a HeapAmount) Add(b HeapAmount) HeapAmount
func (a HeapAmount) Sub(d HeapAmount) HeapAmount
func (a HeapAmount) String() string
```

- An amount that mentions a ghost `perm` parameter is a **linear term over
  `RatSort`**, as `solver/API.md` defines. `heap` never evaluates it.
- **Closed means decided now; open means an obligation.** An amount is closed
  when `Term()` has no free constant that stands for a parameter or a
  wildcard. `IsZero`, `IsPositive`, `IsFull` are exact for closed amounts and
  return `false` for open ones; the caller must then record the obligation
  (§4).
- `HeapFraction(n, 0)` must not be called. Typing reports
  `contract_not_well_formed:division_by_zero` at the clause first.
- There is **no `Covers` and no `Possible` on amounts**: whether a demand can
  be met is a question about the whole store (§3, §4), because what is held
  is a sum over every chunk that may be the same location.

## 2. Locations: one form for each cell

`review/FINDINGS.md` F22: a `HeapLoc` with a field name and an index never
equated `p.val` with `*x` when `x == &p.val`, so correct programs were
refuted. Gobra's encoding decides it (`INTEGRATION.md` §3,
"one form for each cell").

```go
// raw_heap_store.go
type HeapRef struct{ t *logic.Term } // Opaque("Ref")
func HeapNilRef(b *logic.Builder) HeapRef
func HeapRefOf(t *logic.Term, at token.Position) (HeapRef, error)
func (r HeapRef) Term() *logic.Term
func (r HeapRef) IsNil() bool // the nil constant only

// HeapLoc is one addressable cell: ONE reference term and the sort of the
// cell's value. No field name, no index.
type HeapLoc struct {
	Ref  HeapRef
	Sort *logic.Sort // the sort of the cell's value; never nil
}

// HeapField is `&p.f`: Apply(field_T_f, p), a function into Ref declared
// once per (struct sort, index) with Builder.Func. The facts returned are
// added where the term is made: rev_T_f(field_T_f(p)) == p, and
// field_T_f(nil) == nil.
func HeapField(b *logic.Builder, p HeapRef, structSort *logic.Sort, index int, fieldSort *logic.Sort) (HeapLoc, []*logic.Term)

// HeapElement is `&a[i]`: Apply(elem, a, i). Its facts hold only within the
// bounds: 0 <= i < len(a) ==> first(e) == a and second(e) == i.
func HeapElement(b *logic.Builder, a, i, length *logic.Term, elemSort *logic.Sort, at token.Position) (HeapLoc, []*logic.Term, error)
```

So `*x` and `p.f` are one cell when `x == &p.f`, and two fields of one
struct differ because `rev_a(field_a(p)) == p` and `rev_b(field_b(p)) == p`
with `a` and `b` at different indices; that the two differ is not a fact in
Gobra either. A pointer to a struct without fields is refused. Cells whose
value sorts differ are never the same cell. Controls
`field-pointer-plain-pointer` (F22's program) and `two-fields-apart`, both
positive.

## 3. The store: a list of chunks

```go
// raw_heap_store.go
type HeapChunk struct { // immutable
	Loc    HeapLoc     // a location; or
	Inst   *HeapInst   // a predicate instance; exactly one of Loc, Inst is set
	Amount HeapAmount
	Value  *logic.Term // nil when no value is known
}
type HeapInst struct { // built by abstraction; heap treats it as opaque
	Name string
	Args []*logic.Term
}

type HeapStore struct { /* unexported: an ordered list of chunks */ }
// key is built from logic.Term.Key() of every part: each chunk's location
// terms, amount terms, value term and instance arguments, and every
// snapshot a chunk holds. Never from ID() or a Go pointer across builders.
// Two stores with equal keys are equal in every execution. [F8]
func (s *HeapStore) key() string
func (s *HeapStore) Chunks() []HeapChunk // for a consumer's own obligations
func HeapEmpty() *HeapStore             // holds nothing

// Held is the amount held at l: Σ over chunks Ite(same(m, l), amount(m), 0),
// where same(m, l) is equality of the Ref terms, equal Field, and equal
// Index terms. [corrected]
func (s *HeapStore) Held(l HeapLoc) *logic.Term
func (s *HeapStore) HeldInst(i HeapInst) *logic.Term // equality of Name and of every argument term

// Add returns a store with one more chunk. It never merges, never checks and
// never fails: an amount over one is recorded, and §8 reports it.
func (s *HeapStore) Add(c HeapChunk) *HeapStore

// Update returns the store in which every chunk's amount is
// Ite(same(m, l), to, amount(m)), and every chunk's value is
// Ite(same(m, l), v, value(m)). [F3] Nothing is removed by syntax: which
// chunks are at l depends on the facts of the path, so the update is a
// term and stays one. A chunk is dropped only when its new amount is the
// numeral 0 and it has no value left to give.
func (s *HeapStore) Update(l HeapLoc, to HeapAmount, v *logic.Term) *HeapStore

// UpdateShare returns the store after exhaling d from l: each chunk gives up
// Ite(same(m, l), min(amount(m), still wanted), 0), where "still wanted" is
// what is left of d after the chunks before m. [F3] Exhale is built on it.
func (s *HeapStore) UpdateShare(l HeapLoc, d HeapAmount) (out *HeapStore, taken []*logic.Term /* per chunk */)

A consumer never edits a chunk. It reads `Held` to build an obligation and
`Add`/`Remove` to change the store.

**Facts the store records with every exhale and inhale** (reason strings are
the integrator's, `V/gobra_error.go`; new pairs are in `REQUESTS.md`):

- `held(l) <= 1` for every location `l` the store has a chunk for.
- `held(l) > 0 ==> !l.Ref.IsNil()`: every chunk with a positive amount at a
  location carries the fact that its reference is not nil.
- **Values.** For every two chunks with term-equal locations **whose own
  amounts are both positive**: `value(m) == value(n)`. A fact, never
  something to forget. [corrected] The premise is each chunk's own amount,
  **never `held(l)`**: after `add` a frame chunk with amount 0 and the
  loop's chunk with amount 1 share one `held(l) == 1`, and on `held(l)` the
  rule would relate the stale frame value to the loop's new one.
  [F3; integrator's second review]
- Instances have **no upper bound** (`abstraction/SEMANTICS.md`: folding
  twice with no permission in the body leaves two instances).

## 4. Inhale and exhale

Each returns a new store; nothing is mutated on failure.

```go
// Inhale adds one chunk: amount at l, with value v (nil keeps "no value"
// known). Total. What requires, inhale, fold, allocation and a callee's
// ensures acc do.
func (s *HeapStore) Inhale(l HeapLoc, amount HeapAmount, v *logic.Term) *HeapStore // v nil: one fresh constant of l's sort, made once
func (s *HeapStore) InhaleInst(i HeapInst, amount HeapAmount, body *HeapSnapshot) *HeapStore

// Exhale removes amount from l. On failure the store is unchanged and the
// failure carries the Gobra id. What ensures, exhale, unfold and a call's
// requires do. write selects the write rule (held >= 1).
func (s *HeapStore) Exhale(l HeapLoc, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)
func (s *HeapStore) ExhaleWrite(l HeapLoc, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)
func (s *HeapStore) ExhaleInst(i HeapInst, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)
```

The exact rule for `Exhale(l, d)`, in this order:

1. **Well-formedness of `d`.** Every amount owes `0 <= d` before it is
   inhaled or exhaled, and the obligation is recorded by `heap`
   (`NonNegative`), not left to typing: with `p == -1/2`, `Le(p, held)`
   passes, `min(amount, p)` is negative, and the share would make the store
   **gain** permission. The reason is
   `negative_permission_error` (`NegativePermissionReason`,
   `VerifierError.scala:537`), under the site of what is evaluated: `r.site`
   for an inhale, so a contract, an invariant or a predicate
   (`predicate_not_well_defined` in `issues/001057-2.gobra`), and the site of
   the demand for an exhale. Division by zero is typing's. Control
   `control-negative-amount`.
2. **Nil. [corrected]** `held(l) > 0 ==> !IsNil(l.Ref)` is a fact of every
   chunk. So exhaling any positive `d` at a location whose reference is nil
   can never be met: it is a **permission** failure, never a separate nil
   check. Upstream: `acc(&c.val)` of a nil `c` is `fold_error:permission_error`
   (`predicates/mpredicates-nil-receiver.gobra:35`), and Gobra's encoding of
   `c.val` is a bare `FieldAccess(c, val)` with no null assert
   (`enc/combinators/LeafTypeEncoding.scala:68-71`), so Viper fails it for
   insufficient permission. **No fixture annotates a plain `*p` or `p.f`
   through nil**, so this lane claims no id for that case beyond what rule
   2 gives: `…:permission_error`. The one exception is an interface call on a
   nil interface, `precondition_error:receiver_is_nil_error`
   (`mpredicates-nil-receiver.gobra:99`, `issues/000408`), which is
   `abstraction`'s.
3. **Permission. One obligation, not one per pair.** [corrected]
   `r.check(s, termBool(b.Le(d, held(l))), reason, at)`, with `held(l)` the
   §3 sum over every chunk that is term-equal to `l`. With `acc(x,1/2) && acc(y,1/2) && x == y` the write
   `*x = 1` is allowed, since `held(x) = 1/2 + 1/2 = 1`; and when `x` is held
   fully, exhaling `acc(x)` does not fail because some `y` with nothing held
   might equal `x`. `ExhaleWrite` is `held(l) >= 1`.
4. **Working copy, left to right.** The exhale of a conjunction takes each
   conjunct in order from a copy, so a second demand on the same location
   sees the first's remainder: `acc(x,1/2) && acc(x,1/2)` from a full `x`
   succeeds and leaves nothing (`fields-fail1`).
5. **Removal is an update of every chunk.** [F3] `UpdateShare`: chunk `m`
   gives up `Ite(same(m, l), min(amount(m), still wanted), 0)`, in chunk
   order, `still wanted` being `d` minus what the chunks before `m` gave.
   A chunk is dropped only when its amount is the numeral 0. Nothing is
   selected by syntax: with `acc(x,1/2)`, `acc(y,1/2)`, `x == y`, a write
   that removed "the chunk written x" and kept "the chunk written y" would
   make `held(x) = 3/2`, contradict `held(x) <= 1` and prove
   `assert false`. Control `control-alias-write-then-false`.
6. **Havoc.** When no chunk for `l` is left with a positive amount, the
   value of `l` is gone: a later `Inhale` without a value leaves it unknown
   (§5).

`Exhale(l, HeapNone())` succeeds and havocs nothing: `acc(x, noPerm)` is
`true`. `Exhale(l, _)` from `held(l) == 0` fails permission
(`fields-wildcard-fail1`, the write). **A wildcard demand `d = _` is the
obligation `held(l) > 0`**, and what it removes is a fresh `c` with
`0 < c < held(l)` (§1); what is left is `held(l) - c`, positive only if
`held(l)` had a positive exact part. So `_` taken from `_` leaves nothing of
known size but still reads (§5).

## 5. Values and havoc

`72390f7`, which is Silicon's executor semantics:

- A value is known **only while some chunk at the location is positive**. An
  exhale that leaves `held(l)` not positive removes every chunk's value; a
  later inhale does **not** restore it. `fields-fail1` reads `x.val` after
  two calls taking `1/2` each and fails `permission_error`; getting
  permission back never gives back the value.
- **Read** makes one fresh constant `v` of the cell's sort and returns, for
  every chunk `c` that may be at `l`, the fact
  `same(c, l) && 0 < amount(c) ==> v == c.Value`, added with `knowing`, plus
  the read's own obligation `0 < held(l)`. No chunk is preferred and no
  numeral is needed, so a read is right wherever the facts decide which
  chunks are at `l`. **Integrator's fourth review:** a read that returned
  the first chunk's value under an `Ite` refuted `assert *x == 1` when
  `acc(y)` came first and `y` might be `x`; one that needed a positive
  numeral went unknown after any exhale by a term; and one over a chunk
  with no value made a new unknown per read, refuting `assert *x == *x`.
  Three **positive** controls: `read-alias-order`, `read-after-exhale`,
  `read-same-twice`. A store that loses values is as wrong for parity as
  one that invents them. One shortcut is allowed: exactly one chunk at `l`
  by syntax, every other syntactically apart, its amount a positive
  numeral: its value is the value.
- **A chunk always has a value.** `Inhale` with no value makes one fresh
  constant of the cell's sort, once. A chunk an exhale zeroed keeps its
  value for the frame; the facts and the read use it only when its own
  amount is positive.
- **Write**: `held(l) >= 1`, then every chunk at `l` gets amount
  `Ite(same, 0, amount)` [F3] and keeps its old value for the frame only,
  then one chunk `{l, 1, new value}`. `held(l)` is then exactly 1.
- **Two chunks, one value.** When frame and invariant both hold a positive
  part of one location, their values are equal: a fact (§3), recorded
  rather than forgotten. [corrected] This is `wildcard-simple2`: the
  invariant re-states `x.val == 42`, and the frame's chunk for `x.val` is
  related to it, so the loop keeps the value.
- **A wildcard keeps reading across a havoc**, and reads the havoc symbol.
- **A modular call** removes every given-away location's chunks with the
  callee's requires, left to right, then inhales the callee's `ensures acc`
  chunks with fresh values where nothing was kept. **There is no "never more
  than was transferred" rule** [corrected]: that was a limit of the old
  engine. A constructor's `ensures acc(&r, 1)` for a fresh result returns
  new permission, and a callee may return more than a particular caller
  gave. The old engine's `record call returned permissions exceed the
  transferred permissions` goal is dropped from this lane; `fields-fail1`
  and `wildcard-fail1` never needed it.
- **A loop** havocs exactly what §6 step 2 says.
- Countermodels print a havoc symbol as `$heap-havoc-N (module summary, not
  concrete execution)`; it is never a concrete witness.

## 6. Loops with invariants

`INTEGRATION.md` §4, which holds. The executor calls these; each is pure.

```go
// raw_heap_loop.go
func HeapEmpty(b *logic.Builder) *HeapStore

// Add returns a store with, at every location, the sum of what s and t hold,
// and at every instance likewise. Values: where both have a chunk for one
// location with positive amount, the rule on values (§3) is a fact and s's
// value is kept; where only one has, that amount and value are kept; where
// neither, nothing. Used ONLY to put the frame and the invariants together:
// at the head, after the loop, and for a break's exit. [corrected]
func (s *HeapStore) Add(t *HeapStore) *HeapStore

```

**No `Forget`, and no join of two paths.** [corrected] The executor forgets
written variables and keeps paths apart; the store has nothing to forget
because the body never sees the frame.

The rule, with `S` the entry state, `F` the frame and `I` the invariants:

1. **Establish.** `F, fail := S.Exhale(invariants…)`; a failure is
   `invariant_establishment_error` at the invariant.
2. **Body.** Starts from `I` alone: `HeapEmpty()` with the invariants
   inhaled, values fresh. **Without `F`.** [corrected] A body that needs a
   permission the invariants do not mention fails. With `x` held fully and
   `*x == 1`, `for i := 0; i < n; i++ { *x = 2 }` whose invariant does not
   mention `x` fails the write with `assignment_error:permission_error`.
   Control `control-loop-without-frame`.
3. **Preserve.** At the end of the body, **exhale the invariants from that
   state alone**. [corrected] Not from `B.Add(I)`, which would always
   succeed by adding what it then checks. A failure is
   `invariant_preservation_error`.
4. **After the loop.** The executor's `framed` calls `add(frame, held)`: the
   frame plus what the body leaves. No `Fresh` is needed: the head already
   has fresh values from inhaling the invariants. `add` returns the facts of
   §3 for the result, so two chunks at one location with positive own
   amounts have equal values. A `break` leaves with the frame added to what
   it held at the break.

**Two paths that meet are never added.** [corrected] Each held the
permission in a different execution. With `requires acc(x, 1/2)`,
`if b {} else {}`, then `*x = 1`: adding the paths would hold 1 and prove
the write, which is false. The executor keeps paths apart; the store offers
no path join. Control `control-paths-not-joined`.

## 7. Predicate instances

```go
// raw_heap_named.go
// HeapSnapshot is the body of a folded instance: for each location in the
// body, the value it had when the fold happened. abstraction builds it from
// the chunks it exhaled; heap stores it in the instance's chunk and gives it
// back on unfold. It is not a snapshot of the whole heap (§9).
type HeapSnapshot struct {
	Values map[HeapLoc]*logic.Term // keyed by term equality through the store's own key
}
func (s *HeapStore) HeldInst(i HeapInst) *logic.Term
func (s *HeapStore) InhaleInst(i HeapInst, amount HeapAmount, body *HeapSnapshot) *HeapStore
func (s *HeapStore) ExhaleInst(i HeapInst, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapFailure)
func (s *HeapStore) SplitInst(i HeapInst, amount HeapAmount, site HeapSite, at token.Position) (*HeapStore, *HeapResource, *HeapFailure)
func (s *HeapStore) JoinInst(r *HeapResource) *HeapStore // returns the store [corrected]
```

- An instance is held under **equality of its argument terms**, in this
  store, not syntactic keys. [corrected] `requires holds(x) && x == y`,
  `unfold holds(y)` succeeds: `HeldInst(holds(y))` sums the chunk for
  `holds(x)` because `x == y` is a fact. The equality obligation is
  `heap`'s; `abstraction` only names the instance.
- `fold acc(P(e), p)`: `abstraction` exhales the body's locations, each with
  `p·(body amount)` at `HeapSiteFold`, then `InhaleInst(P(e), p, snapshot of
  those values)`. `unfold` is the reverse: `ExhaleInst` at `HeapSiteUnfold`,
  then inhale each body location with its snapshot's value.
- A value is restored by an unfold **only** from the instance's snapshot:
  fold-then-unfold with some instance held throughout gives back the same
  cell values; with all of it given up, only the body's own facts are known.
- Instances have no upper bound (§3). A nil receiver is a permission
  failure (§4 rule 2), except an interface call's `receiver_is_nil_error`,
  which is `abstraction`'s.

## 8. Inconsistent stores

`Add` past one is recorded, never truncated, and the facts `held(l) <= 1`
then contradict the path. There is **no general check for a contradictory
path**, and there must not be one: a path that contradicts itself is normal
and upstream proves it (`FINDINGS.md` F7). The rule that keeps this sound is
that **every fact `heap` adds is true in every execution**; F3 is the case
where an update by syntax added one that was not. The integrator's entry
check covers only the entry state. Control `control-sum-above-full` is
decided by that entry check: 5/4 at one location is unsatisfiable at entry.

## 8a. The store exists from the function's entry

A lane that makes its store on first use passes the executor's "has a store"
check with none, and a loop body can then create one that `leave` drops
(`FINDINGS.md` F8). So **`heap` puts `HeapEmpty()` into
`jumpState.stores["heap"]` at the entry state of every function it lowers**,
before any clause is read, whether or not the function mentions a pointer.
A missing store can then never mean "nothing is held" by default: it is a
bug in this lane. The entry state is `r.entry`, which `old` reads (§9).
[F8]

## 9. Old and labelled states

`old` means the function's entry, and the integrator keeps that:
`jumpRun.entry` is the entry `jumpState`, so the entry heap is
`r.entry.stores["heap"]` (`46e58d9`). `heap` adds only a read from a past
store:

```go
// raw_heap_old.go
// ReadOld is the rvalue `old(*p)` / `old(p.f)`: it records the demand
// held(entry, l) > 0 under reason, then gives the value the entry store
// had at l. ok is false when that store holds nothing positive there.
func ReadOld(entry, s *HeapStore, l HeapLoc, r *jumpRun, state jumpState, reason string, at token.Position) (*logic.Term, bool)
```

Upstream desugars `old` in a postcondition to `LabeledOld(fresh, e)` with the
label placed before the proof body (`Desugar.functionMemberOrLitD`), so `old`
in `ensures` always means function entry, also inside a loop's invariant.
`old[L](e)` reads the store that `jumpState` held at `label L:`. `old` in a
`requires` is a `type_error` upstream; typing refuses it. Reading an entry
value never changes the current `Held`. There is no `HeapSnapshot` and no
`Label()` of heap's own: a past store *is* the snapshot. An instance's body
values (§7) are the only exception, and those live in the chunk.

## 10. What a failed exhale reports

The Gobra id is `<localId of the site>:<reason id>`
(`VerifierError.id = (localId :: reasons.map(_.id)).mkString(":")`;
`InsufficientPermission` → `permission_error`, `AssertionFalse` →
`assertion_error`).

```go
// raw_heap_failure.go
type HeapSite uint8
const (
	HeapSiteAssert HeapSite = iota + 1 // assert
	HeapSiteAssign                     // *p = v, p.f = v, a[i] = v
	HeapSiteLoad                       // seq(s), a read that is itself a permission check
	HeapSitePre                        // a call's requires, at the call
	HeapSitePost                       // ensures, at the function
	HeapSiteExhaleStmt                 // exhale (...)
	HeapSiteFold
	HeapSiteUnfold
	HeapSiteInvariant                  // an invariant: well-formed, established, preserved
)
type HeapFailure struct {
	Site      HeapSite
	At        token.Position
	Held, Wanted HeapAmount
}
func (f *HeapFailure) GobraID() string // "" for a combination upstream never reports
func (f *HeapFailure) Reason() string  // the V/gobra_error.go key
```

| Site | id |
|---|---|
| `Assign` | `assignment_error:permission_error` |
| `Load` | `load_error:permission_error` (`slices/slice-to-seq-fail1:8`) |
| `Assert` | `assert_error:permission_error` (`fields-fail1:16,26`) |
| `Pre` | `precondition_error:permission_error` |
| `Post` | `postcondition_error:permission_error`* |
| `ExhaleStmt` | `exhale_error:permission_error` |
| `Fold` | `fold_error:permission_error` (`mpredicates-nil-receiver:35`) |
| `Unfold` | `unfold_error:permission_error` |
| `Invariant` | `invariant_not_well_formed:permission_error`, `invariant_establishment_error:…`, `invariant_preservation_error:…` |

Every failure of `Exhale` is `…:permission_error`: nil is a permission
failure (§4 rule 2) [corrected]. A **pure** false clause is `…:assertion_error`
(`fields-fail1:33`, `wildcard-simple1:22`). \* `perm-fail1` test1 annotates a
bare `postcondition_error` for `ensures acc(i, 1)` against `3/4`; the
annotation wins, and `REQUESTS.md` records it for `review`.

A contract amount that divides by zero is
`contract_not_well_formed:division_by_zero` at the clause (`fields-fail3`); a
Boolean operand is a `type_error` (`fields-fail2`). Both come from typing,
never from `HeapFailure`.

## 11. Through the frontend's registry

The `Inhale` and `Exhale` of `LOWERING.md`, registered by
`feAddLowering("heap", …)` for `"call:acc"`, `"form:&"`, `"sel:field"`,
`"index:array"`, `"index:slice"`, `"star:deref"`, `"lit:pointer"`,
`"stmt:acc"`:

The interface is the integrator's `jumpLowering` (`raw_jump_exec.go`,
`e628f43`), one value per lane with these methods; `heap` implements it for
its keys and refuses the rest with `own == true` and `r.stop`:

```go
inhale(r *jumpRun, e ast.Expr, s jumpState) (jumpState, bool)
// exhale takes e out of s. Values are read in read, which has the stores
// from before the whole assertion, of which e may be a later part
// (INTEGRATION.md §5: values are read in the state before the exhale).
exhale(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (out jumpState, ok, own bool)
value(r *jumpRun, e ast.Expr, s jumpState) (any, bool)
```

The executor calls them only for a clause with exactly one part
(`len(q.parts) == 1`), and hands a conjunction's parts from left to right
through `demand`, which passes `s.stores` as `read`. `heap` puts its new
store into `out.stores["heap"]`.

- `acc(&x.f, p)` calls `Exhale` with the site the `reason` names; `heap`
  records its obligation under exactly the `reason` the integrator passes,
  so `V/gobra_error.go` stays the integrator's.
- `acc` is never a Boolean value: there is no `Values["call:acc"]`.
- The store is `jumpState.stores["heap"]`. It is put there by `heap`'s
  `Inhale` of a `requires` and read by every later operation.

### Places and their cells

A *place* is a reference and a type. A place of type `int`, `bool` or pointer
is one cell. A struct in memory is **not** a cell: it is its fields, down to
those that are cells (`SharedStructComponent.scala:60-69`), so `acc(p)`,
`new(T)`, `&T{..}` and `x@ T` run over `heapLeaves`, and nothing is held at
`p` itself. Its location has the sort `heap:place`, which `heapCell` refuses
in every operation on the store. An array in memory is its elements, in the
same way, up to `heapMaxCells` (32) cells of one place; of length 0 it has
none and `acc` of it says nothing. A struct or an array is read whole
from its cells and stored cell by cell (`heapJoin`, `heapSplit`, between the
cells and the values of the types lane); reading an array whole fails with
`load_error:permission_error`. Refused still, by `heapCell`: a struct without
fields.
A place starts at a pointer's value or at the reference of a variable
declared with `@`, and `heapBase` takes one step at a time, so `&p.in.a` is
`field_0(field_0(p))`. Controls `struct-is-its-fields`, `struct-memory`,
`field-of-field`, `shared-variable`.

### `share`

`share x` at the start of a body puts the body's copy of a parameter or result
in memory (`raw_heap_share.go`; `Desugar.scala:674-725`). The checker defines a
second variable for the body, as if it were `x@ := x`, so the contract keeps
meaning the parameter. A return writes a shared result through `jumpRun.give`
where it stands, in `goBack`, before a loop gives back what it set aside (P25);
`jumpRun.leave` reads it at the end of the function, after deferred calls. All
three are in `raw_jump_exec.go`. Refused: a contract with the address of
a shared name, a return whose later operand could read a shared result that was
just written, and one that gives a shared array anything but a literal.
Controls `share-parameter`, `share-result`, `share-return-in-loop`,
`share-slice-in-contract`.

### Slices

A slice value is one term of the sort `Slice` with the functions `sarray`,
`soffset`, `slen` and `scap`, and `smake` of the four
(`raw_heap_slice.go`; `SlicesImpl.scala`). Equality is equality of the terms.
What `smake` says of its parts is guarded by the parts being proper, as in
Gobra. `heap:alen` is the length of an array in memory: `n` for `[n]T`, or 1
for the nil array. So `0 < len(s)` does NOT say that the array of `s` is not
nil; this lane said so until now, and it is not true in Gobra. `x[i:j:k]`
owes `0 <= i <= j <= k <= cap(x)` under `precondition_error:assertion_error`.
`make` and slice literals are arrays of known length, a chunk for each
element; the content between length and capacity is unknown, as in Gobra.
Refused until *Quantified permission* below is written: a length that is not
constant, more than 32 elements, `acc` of a whole slice, permission under a
quantifier, and a read `s[i]` inside `forall`.

### Quantified permission

`forall i int :: c(i) ==> acc(&s[i], p(i))`, `acc(s)` of a whole slice and
`make` of an unknown length give permission to cells whose number is not
known. **Design, written before the code; the solver lane's `thCloseFacts`
(`72a23d5`) is needed.**

- **One kind of chunk.** A chunk has *indices*, constants that nothing outside
  it mentions, and four terms over them: the condition `c`, the reference `ref`,
  the amount and the value. A chunk without indices is the chunk of section 3,
  with `c` true. Every operation keeps the form: it changes the amount as a
  term over the indices.
- **Names.** What reads a body names values: `b[i]` is a new constant whose
  meaning speaks of the constant for `i`, and so are quotients and choices.
  The four terms are closed as `thClose` does it: `thExpand` replaces every
  constant that was made while the body was read by what it names, before the
  terms go into the chunk, and the assertion is refused if one names nothing.
  Facts of `r.always` about the indices go through `thCloseFacts`. (P23)
- **The index of a reference.** At a location `x` the chunk has
  `Ite(c(k) && ref(k) = x, amount(k), 0)`, where `k = inv_n(x)` and `inv_n` is a
  new function for each chunk and index. It is known on the *path*, never by
  `r.always`: `forall i :: c(i) && 0 < p(i) ==> inv_n(ref(i)) = i`, with the
  trigger `ref(i)`. For permission that is gained this is the injectivity that
  Gobra assumes; for permission that is given up it is stated after the goal of
  injectivity was recorded, and can then be satisfied. So no index is missed:
  neither where permission is held, which would refute what Gobra proves, nor
  where it is given up, which would keep permission that is gone and prove a
  later write (P22). `first` and `second` are not used for this: they are fixed
  only inside the bounds of an array that is not nil. An index that is itself a
  reference under fields only, as in `forall q *T :: acc(&q.x)`, is found by
  `rev_n`, which is exact everywhere. `ref` has to be an application, so that it
  can be a trigger; a choice, such as a pointer read under several chunks, is
  refused.
- **Constants of its own.** Each chunk is made with new constants for its
  indices. The frame of a loop and later versions of a chunk may have the same
  ones, so a chunk is always instantiated by itself, all of its indices at
  once, before it meets the terms of another.
- **Injectivity.** Gobra assumes it where permission is gained
  (`Config.scala:67`, `DefaultAssumeInjectivityOnInhale`) and checks it where
  permission is given up. There the goal is `c(i) && c(j) && ref(i) = ref(j)
  ==> i = j` for two sets of new constants, with the reason
  `qp_assertion_not_injective`. Viper may ask it only for positive amounts; its
  source is not here, so an amount that is not a positive number is refused at
  an exhale until that is known.
- **Giving up.** For arbitrary indices the goal is `c ==> 0 <= p` and then
  `c ==> p <= held(ref)`: with new constants for the indices, no quantifier.
  Then each chunk in turn gives `min(amount, still wanted)` at its own `ref`,
  as in section 4, where what is wanted at `x` is `Ite(c(k) &&
  ref(k) = x, p(k), 0)` with `k = inv_n(x)`.
- **Wildcards.** Gained: one new constant `w` with `0 < w` for all indices.
  Given up: a new function `w` of the reference, known on the path by
  `c ==> 0 < w(ref) && w(ref) < held(ref)`, after `c ==> 0 < held(ref)` was
  recorded. One constant for infinitely many cells might not exist.
- **Values.** New content is a new function of the reference. What is read
  where no chunk has the cell is one fixed function of the reference, no
  longer a new constant: `thClose` can close over it, and the goal `0 < held`
  is recorded before the value is used.
- **Facts.** Those of section 3, `forall` indices of the chunk:
  `c ==> held(ref) <= 1`, `c && 0 < held(ref) ==> ref != nil`, and the equality
  of the values of two chunks. They quantify over the indices and not over all
  references, since the solver gives a counterexample beside a `forall` only
  for bounded integers. Where an index is itself a reference, what cannot be
  proved therefore stays undecided.
- **Mixed bodies.** `c ==> A && B` is `A`, then `B` in the state with `A`. A part
  without permission is assumed as a `forall`, or is a goal for arbitrary
  indices.
- **After a goal.** A goal for arbitrary indices tells the path about these
  constants only. So once it was recorded, its closed form, the `forall`, is
  added to the path, as Viper knows the whole assertion after an `assert`.
- **Refused for now.** A quantified part of a predicate body, since `absCells`
  names each cell and cannot name one of unknown many; and one in `assume`,
  which asks `held`. Both also for `acc(s)` of a slice. (P24)

What the sources here do not show, so that a control about it is not
confirmed: whether injectivity is asked only where the amount is positive, the
order of the three goals of an exhale, whether a gained wildcard is one amount
for all cells, and whether Silicon uses the bound of 1 for quantified chunks.
`forall p *T :: acc(&p.x)` includes nil, so as a precondition it is
contradictory; native stays undecided there.

## 12. What consumers must do

- **Never add two paths.** The executor keeps them apart (§6).
- **Never give the loop body the frame** (§6 step 2).
- **Exhale a callee's requires in source order** from a working copy; two
  actuals that alias are charged by the one `held >= d` obligation each.
- **A `HeapFailure` at `Pre` refutes the caller** even when the callee is
  itself refuted, and the caller is proved again without the callee's pure
  ensures (`Function.WithoutEnsures`).
- **Never substitute a constant for an unknown value.**
- **`key()` must leave nothing out**: every chunk, amount, value symbol,
  instance argument and snapshot, each through `logic.Term.Key()`. [F8] A
  key that omits one makes a false proof when the executor ends a path at a
  repeated state. `raw_heap_store_test.go` pins this with two stores that
  differ in one havoc symbol and must have different keys.
- **Never select chunks by syntax** [F3]: every change to amounts is an
  `Ite` over term equality. `raw_heap_store_test.go` pins F3's program.
- **Every unknown is `Builder.Fresh(hint, sort)`.** F1 is closed
  (`c1f6936`: `"!" + counter + ":" + hint`, so a name cannot repeat), and
  `Const` **refuses a name that starts with `!`**, after which every query
  on that builder is undecided (`solver/API.md`). So no lane names an
  unknown itself, and none keeps a counter: a counter makes a result depend
  on what ran before.

## 13. Controls

`controls/` holds this lane's own programs, each isolating one rule. Their
expected outcome is this lane's reading of upstream; **no upstream run
confirms them**. `manifest.json` holds the sha256 of each and the exact
line of every cited site, computed from the code; `README.md` prints that
table. **This page does not repeat the lines**, so it cannot go stale
against them. `FINDINGS.md` F3 found two rows here that had.

| Control | Rule |
|---|---|
| `alias-charge-once` | §4 rule 3: **proves**. `half` gives back what it takes, so the read through `q` holds also when `p == q` |
| `alias-sum-write` | §4 rule 3: `acc(x,1/2) && acc(y,1/2) && x == y` allows `*x = 1` |
| `alias-sum-write-noeq` | §4 rule 3: without `x == y` the write is refuted |
| `alias-write-then-false` **[F3]** | §4 rule 5: the same write, then `assert false`, is **refuted**. A store that removes by syntax proves it |
| `nil-deref` | §4 rule 2 **[corrected]**: a permission failure |
| `charged-twice` | §4 rule 4: the second call's precondition fails |
| `sum-above-full` | §8: unknown, an inconsistent entry |
| `read-after-giveaway` | §5: a value is not restored |
| `loop-without-frame` | §6 step 2 **[corrected]** |
| `paths-not-joined` | §6 **[corrected]** |
| `frame-invariant-values` | §3 values, §6 step 4 **[corrected]** |
| `wildcard-from-h` | §1, §4 **[corrected]** |
| `instance-args-equal` / `-notequal` | §7 **[corrected]**, twins |

## 14. Lowering to the solver

Obligations are `*logic.Term` over `RatSort` and `Opaque` refs, sent through
`smt.Check` whole (`INTEGRATION.md` §1). The exact obligations, each from a
named fixture or control, are in `REQUESTS.md`.
