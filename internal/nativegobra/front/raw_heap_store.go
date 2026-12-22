package front

// Heap locations and the heap store: docs/parity-lanes/heap/RESOURCES.md
// sections 2 to 8a. The store is the jumpStore under "heap"
// (INTEGRATION.md section 2): an immutable list of chunks, each a location
// with an amount and a value, all solver terms. What is held at a location
// is the sum over every chunk that is term-equal to it, so aliasing is
// decided by the facts of a path and never by syntax (INTEGRATION.md
// section 3; review/FINDINGS.md F3). Predicate instances are not here: the
// abstraction lane keeps them in its own store, "abs", and reaches locations
// through absCells (raw_heap_cells.go).
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/token"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapLane is the key of this lane's store in jumpState.stores.
const heapLane = "heap"

// HeapRef is a pointer value as a term of sort Opaque("Ref").
type HeapRef struct{ t *logic.Term }

// HeapNilName is the one name of the nil reference.
const HeapNilName = "heap:nil"

func heapRefSort() *logic.Sort { return logic.Opaque("Ref") }

// HeapNilRef is nil.
func HeapNilRef(b *logic.Builder) HeapRef { return HeapRef{t: b.Const(HeapNilName, heapRefSort())} }

// HeapRefOf is a reference from a pointer value, which typing has made a
// term of sort Ref.
func HeapRefOf(t *logic.Term, at token.Position) (HeapRef, error) {
	if t == nil || !t.Sort().Equal(heapRefSort()) {
		return HeapRef{}, unsupported(at, "a heap reference must be a term of sort Ref")
	}
	return HeapRef{t: t}, nil
}

func (r HeapRef) Term() *logic.Term { return r.t }

// IsNil reports the nil constant only. `p == nil` for a formal is a fact of
// the path, not a property of the term.
func (r HeapRef) IsNil() bool {
	return r.t != nil && r.t.Op() == logic.OpConst && r.t.Name() == HeapNilName
}

// HeapLoc is one addressable cell: a reference, a field name for p.f ("" for
// *p and a[i]), an index term for a[i], and the sort of the cell's value.
// The sort is needed when the value is unknown: an unknown is a fresh term
// of that sort (INTEGRATION.md section 3). Two locations are the same cell
// when their terms are equal, which is a question for the facts.
type HeapLoc struct {
	Ref   HeapRef
	Field string
	Index *logic.Term // nil, or a term of sort Int
	Sort  *logic.Sort // the sort of the cell's value; never nil
}

// HeapChunk is immutable: a location, an amount and a value. Value is nil
// when no value is known for the location.
type HeapChunk struct {
	Loc    HeapLoc
	Amount HeapAmount
	Value  *logic.Term
}

// HeapStore is an ordered list of chunks. Every operation returns a new
// store; nothing is mutated.
type HeapStore struct {
	chunks []HeapChunk
	b      *logic.Builder
}

// HeapEmpty is the store holding nothing. b is the function's one builder
// (raw_jump_terms.go); every term the store makes comes from it.
func HeapEmpty(b *logic.Builder) *HeapStore { return &HeapStore{b: b} }

// Chunks lists the chunks, for a consumer's own obligations.
func (s *HeapStore) Chunks() []HeapChunk { return slices.Clone(s.chunks) }

// Builder is the store's builder.
func (s *HeapStore) Builder() *logic.Builder { return s.b }

func (s *HeapStore) with(c []HeapChunk) *HeapStore { return &HeapStore{chunks: c, b: s.b} }

// Inhale adds one chunk: amount at l. A chunk ALWAYS has a value: v, or
// when v is nil one fresh constant of the cell's sort, made once here.
// Without that, a read of an inhaled location would make a different
// unknown each time and refute `assert *x == *x` (the integrator's fourth
// review). It is total. What requires, inhale, fold, allocation and a
// callee's ensures acc do. (Not Add: Go has no overloading, and add is the
// store's join for a loop's frame.)
func (s *HeapStore) Inhale(l HeapLoc, amount HeapAmount, v *logic.Term) *HeapStore {
	if v == nil {
		v = s.freshValue(l)
	}
	return s.with(append(slices.Clip(s.chunks), HeapChunk{Loc: l, Amount: amount, Value: v}))
}

// heapOf is the store under "heap" in s, and whether it is there. A missing
// store is a bug in this lane: entry puts one at the function's entry
// (RESOURCES.md section 8a; FINDINGS.md F8).
func heapOf(s jumpState) (*HeapStore, bool) {
	st, ok := s.stores[heapLane]
	if !ok {
		return nil, false
	}
	h, ok := st.(*HeapStore)
	return h, ok
}

// same is the term `m = l`: equality of the reference, the field name and
// the index term.
func (s *HeapStore) same(m, l HeapLoc) *logic.Term {
	if m.Field != l.Field {
		return s.b.False()
	}
	eq := s.b.Eq(m.Ref.t, l.Ref.t)
	if (m.Index == nil) != (l.Index == nil) {
		return s.b.False()
	}
	if m.Index == nil {
		return eq
	}
	return s.b.And(eq, s.b.Eq(m.Index, l.Index))
}

// Held is what is held at l: the sum over the chunks of
// Ite(same(m, l), amount(m), 0). It is a term, so it ranges over every
// chunk that the facts may prove to be at l. INTEGRATION.md section 3.
func (s *HeapStore) Held(l HeapLoc) HeapAmount {
	sum := heapZero(s.b)
	for k := range s.chunks {
		c := &s.chunks[k]
		sum = s.b.Add(sum, s.b.Ite(s.same(c.Loc, l), c.Amount.t, heapZero(s.b)))
	}
	return HeapAmount{t: sum}
}

// heapMin is the smaller of two RatSort terms: Ite(Le(x, y), x, y). The
// integrator's answer to REQUESTS.md: the solver adds nothing for it.
func (s *HeapStore) heapMin(x, y *logic.Term) *logic.Term {
	return s.b.Ite(s.b.Le(x, y), x, y)
}

// alive reports whether a chunk is still worth a list entry: one whose
// amount is the numeral 0 and that has no value is dropped. Nothing else is.
func alive(c *HeapChunk) bool {
	if c.Value != nil {
		return true
	}
	n, ok := c.Amount.numeral()
	return !(ok && n.Sign() == 0)
}

// NonNegative is the obligation every amount owes before it is inhaled or
// exhaled: 0 <= amount. Without it acc(x, p) with p == -1/2 passes
// Le(p, held), the share min(amount, p) is negative, and the store GAINS
// permission (the integrator's third review). The amount comes from a
// contract or an invariant, so its site is contract_not_well_formed or
// invariant_not_well_formed and the reason is negative_permission_error
// (VerifierError.scala: NegativePermissionReason): failure(site,
// "negative_permission_error"). No upstream fixture carries the id; it is
// taken from the source. Control control-negative-amount.
func (s *HeapStore) NonNegative(amount HeapAmount) *logic.Term {
	return s.b.Le(heapZero(s.b), amount.t)
}

// Exhale takes amount from l in Viper's order (RESOURCES.md section 4). The
// demand is the one obligation held(l) >= amount, evaluated on the store
// before the exhale. The caller records NonNegative(amount) first. The new store is built in ONE pass over the chunks by
// position: chunk m gives up Ite(same(m, l), min(amount(m), still wanted),
// 0), still wanted being amount less what the chunks before m gave. Two
// chunks written at the same location are two entries and are never matched
// to each other, so acc(x, 1/2) twice, exhale acc(x, 3/4), leaves exactly
// 1/4. (The first draft matched chunks by location and set both to 1/4,
// then both to 0: 1/2 was left. Integrator's review; F3.)
func (s *HeapStore) Exhale(l HeapLoc, amount HeapAmount) (after *HeapStore, goal *logic.Term) {
	goal = s.b.Le(amount.t, s.Held(l).t) // after NonNegative(amount)
	out := make([]HeapChunk, 0, len(s.chunks))
	still := amount.t
	for _, c := range s.chunks {
		share := s.b.Ite(s.same(c.Loc, l), s.heapMin(c.Amount.t, still), heapZero(s.b))
		still = s.b.Sub(still, share)
		nc := HeapChunk{Loc: c.Loc, Amount: HeapAmount{t: s.b.Sub(c.Amount.t, share)}, Value: c.Value}
		if alive(&nc) {
			out = append(out, nc)
		}
	}
	return s.with(out), goal
}

// Write is a store through l: every chunk at l gets amount 0 and a fresh
// chunk holds the full permission with the new value, so held(l) is exactly
// 1 afterwards, whatever else was at l. The write rule is the caller's
// goal, held(l) >= 1, evaluated before the write. [F3]
func (s *HeapStore) Write(l HeapLoc, value *logic.Term) (after *HeapStore, goal *logic.Term) {
	goal = s.b.Le(HeapFull(s.b).t, s.Held(l).t)
	out := make([]HeapChunk, 0, len(s.chunks)+1)
	for _, c := range s.chunks {
		same := s.same(c.Loc, l)
		// The old value stays on the chunk for the frame, but its amount is
		// now Ite(same, 0, amount), so Read and Facts never use it at l.
		nc := HeapChunk{Loc: c.Loc, Amount: HeapAmount{t: s.b.Ite(same, HeapNone(s.b).t, c.Amount.t)}, Value: c.Value}
		if alive(&nc) {
			out = append(out, nc)
		}
	}
	if value == nil {
		value = s.freshValue(l)
	}
	return s.with(append(out, HeapChunk{Loc: l, Amount: HeapFull(s.b), Value: value})), goal
}

// Read gives the value at l for a read. It makes ONE fresh constant v of
// the cell's sort and returns, for every chunk c that may be at l, the fact
//     same(c, l) && 0 < amount(c)  ==>  v == c.Value
// which the caller adds with knowing, together with the read's own
// obligation 0 < held(l) (heldGoal), recorded first. The facts are true in
// every execution and no chunk is preferred, so a read is right wherever
// the facts decide which chunks are at l, and no numeral is needed.
// The integrator's fourth review of a read that returned the first chunk's
// value under an Ite: with acc(y) && acc(x) && *x == 1 it met y's chunk
// first and refuted `assert *x == 1`; after any exhale the amounts are Ite
// terms, so every later read went unknown; and over a chunk with no value
// it made a new unknown per read, refuting `assert *x == *x`. Controls
// read-alias-order, read-after-exhale, read-same-twice.
// ok is false when no chunk can be at l: the read is then refused by the
// heldGoal, which is false.
// The one shortcut: exactly one chunk is at l by syntax and every other is
// syntactically apart, and that chunk's amount is a positive numeral. Its
// value is the value.

func (s *HeapStore) Read(l HeapLoc) (value *logic.Term, facts []*logic.Term, heldGoal *logic.Term, ok bool) {
	held := s.Held(l)
	heldGoal = s.b.Lt(heapZero(s.b), held.t)
	// The shortcut the integrator allows: exactly one chunk at l, by syntax,
	// with a positive numeral amount: its value is the value.
	if c, one := s.onlyChunkAt(l); one {
		if c.Amount.IsPositive() == HeapYes {
			return c.Value, nil, heldGoal, true
		}
	}
	v := s.freshValue(l)
	any := false
	for k := range s.chunks {
		c := &s.chunks[k]
		same := s.same(c.Loc, l)
		if isFalse(same) {
			continue
		}
		any = true
		facts = append(facts, s.b.Implies(s.b.And(same, s.b.Lt(heapZero(s.b), c.Amount.t)), s.b.Eq(v, c.Value)))
	}
	return v, facts, heldGoal, any
}

// onlyChunkAt is the one chunk whose location is SYNTACTICALLY l, when the
// store has exactly one such chunk and every other is syntactically apart.
func (s *HeapStore) onlyChunkAt(l HeapLoc) (*HeapChunk, bool) {
	var found *HeapChunk
	for k := range s.chunks {
		c := &s.chunks[k]
		same := s.same(c.Loc, l)
		if same.Op() == logic.OpTrue {
			if found != nil {
				return nil, false
			}
			found = c
		} else if !isFalse(same) {
			return nil, false // may be at l: not only-one
		}
	}
	return found, found != nil
}

// freshValue is an unknown value of the cell's sort, one new constant.
func (s *HeapStore) freshValue(l HeapLoc) *logic.Term { return s.b.Fresh("heap-havoc", l.Sort) }

func isFalse(t *logic.Term) bool { return t.Op() == logic.OpFalse }

// Facts are the facts INTEGRATION.md section 3 states for a store:
//
//   - for every location of a chunk, held(l) <= 1;
//   - 0 < held(l) implies the reference of l is not nil;
//   - two chunks at term-equal locations WHOSE OWN AMOUNTS ARE BOTH
//     POSITIVE have equal values.
//
// Each is true in every execution, which is what makes them safe to assume
// (FINDINGS.md F7). The value rule is stated on each chunk's own amount,
// never on held(l): a chunk whose amount an exhale made 0 keeps its value
// for the frame, and after add() held(l) is positive again through the
// other chunk. On held(l) the rule would relate the frame's stale value to
// the loop's new one and prove `assert *x == 1` after a loop that wrote 2
// (the integrator's review). Control control-frame-stale-value.
func (s *HeapStore) Facts(b *logic.Builder) []*logic.Term {
	var out []*logic.Term
	one := HeapFull(b)
	nilRef := HeapNilRef(b).t
	positive := func(a HeapAmount) *logic.Term { return b.Lt(heapZero(b), a.t) }
	for k := range s.chunks {
		l := s.chunks[k].Loc
		held := s.Held(l).t
		out = append(out, b.Le(held, one.t))
		out = append(out, b.Implies(b.Lt(heapZero(b), held), b.Not(b.Eq(l.Ref.t, nilRef))))
		if s.chunks[k].Value == nil || s.chunks[k].Amount.IsPositive() == HeapNo {
			continue
		}
		for j := range s.chunks {
			if j == k || s.chunks[j].Value == nil || s.chunks[j].Amount.IsPositive() == HeapNo {
				continue
			}
			m := s.chunks[j].Loc
			premise := b.And(positive(s.chunks[k].Amount), positive(s.chunks[j].Amount), s.same(m, l))
			out = append(out, b.Implies(premise, b.Eq(s.chunks[k].Value, s.chunks[j].Value)))
		}
	}
	return out
}

// key names the store for diagnostics (jumpStore). It is built from
// logic.Term.Key of every part, so two stores with equal keys are equal in
// every execution; nothing is decided by it today (FINDINGS.md F8).
func (s *HeapStore) key() string {
	var sb strings.Builder
	for _, c := range s.chunks {
		sb.WriteString("chunk{ref=" + c.Loc.Ref.t.Key() + ";field=" + c.Loc.Field + ";")
		if c.Loc.Index != nil {
			sb.WriteString("index=" + c.Loc.Index.Key() + ";")
		}
		sb.WriteString("amount=" + c.Amount.t.Key() + ";")
		if c.Value != nil {
			sb.WriteString("value=" + c.Value.Key())
		}
		sb.WriteString("}")
	}
	return sb.String()
}

// empty is the store that holds nothing (jumpStore).
func (s *HeapStore) empty() jumpStore { return HeapEmpty(s.b) }

// add is the store that holds what both s and other do, and the facts that
// follow from holding both in one execution (jumpStore). Only a frame is
// added, never another path (INTEGRATION.md section 4). The sum is the two
// lists: Held ranges over every chunk by term equality, so a location both
// hold is already summed. The facts are section 3 for the result, with the
// value rule on each chunk's OWN amount: the frame's chunk for a location
// the loop gave away has amount 0 and keeps its old value only for the
// frame, so it is related to nothing.
func (s *HeapStore) add(r *jumpRun, other jumpStore) (jumpStore, []sliceBool) {
	o, ok := other.(*HeapStore)
	if !ok {
		r.stop(unsupported(token.NoPos, "the heap store was added to a store of another lane"))
		return s, nil
	}
	sum := s.with(append(slices.Clip(s.chunks), o.chunks...))
	b := r.logic()
	var facts []sliceBool
	for _, f := range sum.Facts(b) {
		facts = append(facts, termBool(f))
	}
	return sum, facts
}
