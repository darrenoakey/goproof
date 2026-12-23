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
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapLane is the key of this lane's store in jumpState.stores.
const heapLane = "heap"

// HeapRef is a pointer value: a term of sort Opaque("Ref").
type HeapRef struct{ t *logic.Term }

// HeapNilName is the one name of the nil reference.
const HeapNilName = "heap:nil"

func heapRefSort() *logic.Sort { return logic.Opaque("Ref") }

// heapPlaceSort is the Sort of a location whose type is a struct or an
// array. Such a place has a reference, so &p.inner is a pointer, but it is
// no cell: in Gobra its footprint is that of its fields or elements, which
// is `true` when there are none (SharedStructComponent.scala:60-69). No
// value has this sort. heapCell refuses it for every operation on the store
// (review PROOFS2.md, P1 and P2).
func heapPlaceSort() *logic.Sort { return logic.Opaque("heap:place") }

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

// HeapLoc is one addressable cell: ONE reference term and the sort of the
// cell's value. There is no field name and no index (INTEGRATION.md
// section 3, "one form for each cell"; FINDINGS.md F22). Every pointer term
// has sort Ref, and so do structs and arrays in memory: every function below
// is over Ref. `&p.f` is Apply(field_i, p) and `&a[i]` is Apply(elem, a, i),
// as in Gobra (SharedStructComponentImpl.scala, ArraysImpl.scala), so `*x`
// and `p.f` are one cell when x == &p.f. HeapField and HeapElement make
// those terms and return the facts that come with them.
type HeapLoc struct {
	Ref  HeapRef
	Sort *logic.Sort // the sort of the cell's value; never nil
}

// heapFieldFunc is field_i: the reference of the i-th field of a struct at
// p. One function for all struct types: every pointer has sort Ref, so one
// is sound, and it is right for conversions between struct types. Declared
// by Builder.Func, which fails a second declaration with another signature,
// so the name is stable.
func heapFieldFunc(b *logic.Builder, index int) *logic.Func {
	return b.Func("heap:field:"+strconv.Itoa(index), []*logic.Sort{heapRefSort()}, heapRefSort())
}

// heapRevFunc is rev_i: the struct whose i-th field is at r.
func heapRevFunc(b *logic.Builder, index int) *logic.Func {
	return b.Func("heap:rev:"+strconv.Itoa(index), []*logic.Sort{heapRefSort()}, heapRefSort())
}

// HeapField is `&p.f`: the reference of the i-th field of the struct at p.
// The facts returned are true of Gobra's encoding and are added where the
// term is made (INTEGRATION.md section 3):
//   - rev_i(field_i(p)) == p, for every p, nil as well;
//   - field_i(nil) == nil;
//   - rev_i(nil) == nil.
//
// The third is PROOFS2.md P31, and it is a fact, not a consequence. Gobra's
// domain of each struct type says rev_i(get_i(x)) == x for every x, also for
// the nil struct, whose every field is nil (StructEncoding.scala shDfltFunc).
// So there field_i(p) == nil gives p == rev_i(nil), which is that type's nil.
// Here one field_i serves every struct type (all pointers have sort Ref), so
// the type of rev_i(nil) is nowhere: it is stated. With it, a field of a
// struct that is not nil is not nil either, as in Gobra: were field_i(p) nil,
// p would be rev_i(nil), which is nil. Nothing more follows: the two
// implications together say only field_i(p) == nil <==> p == nil. Control
// only-nil-has-nil-fields.
func HeapField(b *logic.Builder, p HeapRef, index int, fieldSort *logic.Sort) (HeapLoc, []*logic.Term) {
	ref := b.Apply(heapFieldFunc(b, index), p.t)
	nilRef := HeapNilRef(b).t
	facts := []*logic.Term{
		b.Eq(b.Apply(heapRevFunc(b, index), ref), p.t),
		b.Implies(b.Eq(p.t, nilRef), b.Eq(ref, nilRef)),
		b.Eq(b.Apply(heapRevFunc(b, index), nilRef), nilRef),
	}
	return HeapLoc{Ref: HeapRef{t: ref}, Sort: fieldSort}, facts
}

// heapElemFunc, heapFirstFunc and heapSecondFunc are elem, first and second
// over Ref, with elem taking an Int index. a is ALWAYS AN ARRAY in memory,
// never a slice: s[i] is elem(sarray(s), soffset(s) + i) with the bounds of
// the array (SlicesImpl.scala). s[1] and s[1:][0] are one cell; with the
// slice itself in elem, first would prove them different, and writing one
// then asserting the old value of the other would be proved (the
// integrator's fifth review). Control slice-element-is-array-element.
func heapElemFunc(b *logic.Builder) *logic.Func {
	return b.Func("heap:elem", []*logic.Sort{heapRefSort(), logic.IntSort()}, heapRefSort())
}

func heapFirstFunc(b *logic.Builder) *logic.Func {
	return b.Func("heap:first", []*logic.Sort{heapRefSort()}, heapRefSort())
}

func heapSecondFunc(b *logic.Builder) *logic.Func {
	return b.Func("heap:second", []*logic.Sort{heapRefSort()}, logic.IntSort())
}

// HeapElement is `&a[i]` for an array a in memory: Apply(elem, a, i). The
// facts returned hold only within the bounds, and a nil array has nil
// elements; without the nil case the two together would be contradictory
// for a == nil (INTEGRATION.md section 3):
//   - a != nil && 0 <= i < len(a)  ==>  first(e) == a && second(e) == i;
//   - a == nil                     ==>  e == nil;
//   - first(nil) == nil and second(nil) == 0, for every reference.
//
// The last line is PROOFS2.md P31. Gobra's arrayNil has length 1 and nil for
// every element (SharedArrayComponentImpl.scala arrayNilFunc), and first and
// second have no axiom outside the bounds (ArraysImpl.scala), so there an
// element of the nil array is nil, its array is the nil array and its index
// is 0. Stated here, since one elem serves every array type. With it an
// element of an array that is not nil is not nil: were elem(a, i) nil, its
// array would be first(nil), which is nil. It agrees with alen(nil) == 1
// (heapArrayFacts) and with an element of a slice of the nil array, which
// stays nil. Control only-nil-has-nil-fields.
//
// length is len(a), a term the caller supplies since only it knows the array.
// For a slice, the caller passes sarray(s), soffset(s) + i and the array's
// length: HeapSliceElement does that.
func HeapElement(b *logic.Builder, a HeapRef, i, length *logic.Term, elemSort *logic.Sort, at token.Position) (HeapLoc, []*logic.Term, error) {
	if length == nil || !length.Sort().Equal(logic.IntSort()) || i == nil || !i.Sort().Equal(logic.IntSort()) {
		return HeapLoc{}, nil, unsupported(at, "an element needs an Int index and the Int length of its array")
	}
	e := b.Apply(heapElemFunc(b), a.t, i)
	nilRef := HeapNilRef(b).t
	notNil := b.Not(b.Eq(a.t, nilRef))
	inBounds := b.And(notNil, b.Le(b.Int(0), i), b.Lt(i, length))
	return HeapLoc{Ref: HeapRef{t: e}, Sort: elemSort}, []*logic.Term{
		b.Implies(inBounds, b.Eq(b.Apply(heapFirstFunc(b), e), a.t)),
		b.Implies(inBounds, b.Eq(b.Apply(heapSecondFunc(b), e), i)),
		b.Implies(b.Eq(a.t, nilRef), b.Eq(e, nilRef)),
		b.Eq(b.Apply(heapFirstFunc(b), nilRef), nilRef),
		b.Eq(b.Apply(heapSecondFunc(b), nilRef), b.Int(0)),
	}, nil
}

// HeapSliceElement is `&s[i]` for a slice s: the element of the ARRAY s is a
// view of, at the offset plus i. sarray and soffset are the slice's array
// and offset as Ref and Int terms; arrayLength is len(sarray(s)). It is
// HeapElement on those, so s[1] and s[1:][0] are one cell.
func HeapSliceElement(b *logic.Builder, sarray HeapRef, soffset, i, arrayLength *logic.Term, elemSort *logic.Sort, at token.Position) (HeapLoc, []*logic.Term, error) {
	return HeapElement(b, sarray, b.Add(soffset, i), arrayLength, elemSort, at)
}

// HeapChunk is immutable: a location, an amount and a value. Value is nil
// never: Inhale always stores one (RESOURCES.md section 5).
type HeapChunk struct {
	Loc    HeapLoc
	Amount HeapAmount
	Value  *logic.Term
	Many   *HeapMany // nil for one cell; see raw_heap_quantified.go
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

// Goals are the obligations a caller must record, in order, before it uses
// what an operation returned (FINDINGS.md F20: a duty that is only a
// comment is a duty one forgotten call breaks). Each is a *logic.Term of
// sort Bool: record them with r.check under the facts of the path.
type Goals []*logic.Term

// HeapFacts are what an operation lets the caller ASSUME, because it made
// them so (a fresh constant it chose, a term it built). They are never
// checked: nothing proves `0 < c < h` of a fresh c. A fact recorded with
// r.check would refute every wildcard, so Goals and HeapFacts are returned
// separately and never in one list (INTEGRATION.md section 3, Amounts).
type HeapFacts []*logic.Term

// Inhale adds one chunk: amount at l, with value v. A chunk ALWAYS has a
// value: v, or when v is nil one fresh constant of the cell's sort, made
// once. It is total. The goals are `0 <= amount` first: no amount in a
// chunk is negative, and everything rests on that. What requires, inhale,
// fold, allocation and a callee's ensures acc do. (Not Add: Go has no
// overloading, and add is the store's join for a loop's frame.)
func (s *HeapStore) Inhale(l HeapLoc, amount HeapAmount, v *logic.Term) (*HeapStore, Goals, HeapFacts) {
	if v == nil {
		v = s.freshValue(l)
	}
	out := s.with(append(slices.Clip(s.chunks), HeapChunk{Loc: l, Amount: amount, Value: v}))
	return out, Goals{s.NonNegative(amount)}, nil
}

// heapOf is the store under "heap" in s, and whether it is there. A missing
// store is a bug in this lane: entry puts one at the function's entry
// (RESOURCES.md section 8a; Findings F8).
func heapOf(s jumpState) (*HeapStore, bool) {
	st, ok := s.stores[heapLane]
	if !ok {
		return nil, false
	}
	h, ok := st.(*HeapStore)
	return h, ok
}

// same is the term `m = l`: equality of the two reference terms. Two cells
// with different value sorts are never the same cell.
func (s *HeapStore) same(m, l HeapLoc) *logic.Term {
	if !m.Sort.Equal(l.Sort) {
		return s.b.False()
	}
	return s.b.Eq(m.Ref.t, l.Ref.t)
}

// Held is what is held at l: the sum over the chunks of
// Ite(same(m, l), amount(m), 0). It is a term, so it ranges over every
// chunk that the facts may prove to be at l. INTEGRATION.md section 3.
func (s *HeapStore) Held(l HeapLoc) HeapAmount {
	sum := heapZero(s.b)
	for k := range s.chunks {
		c := &s.chunks[k]
		there, amount, _ := s.at(c, l)
		sum = s.b.Add(sum, s.b.Ite(there, amount, heapZero(s.b)))
	}
	return HeapAmount{t: sum}
}

// NonNegative is 0 <= amount, the obligation every amount owes before it is
// inhaled or exhaled. With p == -1/2, Le(p, held) passes, the share
// min(amount, p) is negative, and the store would GAIN permission
// (the integrator's third review; F20). Its site is the clause or the
// invariant and its reason negative_permission_error
// (VerifierError.scala: NegativePermissionReason).
func (s *HeapStore) NonNegative(amount HeapAmount) *logic.Term {
	return s.b.Le(heapZero(s.b), amount.t)
}

// heapMin is the smaller of two RatSort terms: Ite(Le(x, y), x, y). The
// solver's Builder.Min is the same abbreviation.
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

// Exhale takes amount from l in Viper's order (RESOURCES.md section 4). The
// goals, in order, are `0 <= amount`, then the one demand held(l) >= amount
// evaluated on the store before the exhale. The new store is built in ONE
// pass over the chunks by position: chunk m gives up Ite(same(m, l),
// min(amount(m), still wanted), 0), still wanted being amount less what the
// chunks before m gave. Two chunks written at the same location are two
// entries and are never matched to each other, so acc(x, 1/2) twice, exhale
// acc(x, 3/4), leaves exactly 1/4. (A first draft matched chunks by location
// and set both to 1/4, then both to 0: 1/2 was left. Integrator's review;
// F3.) The site names the Gobra error, for failure(site, "permission_error").
func (s *HeapStore) Exhale(l HeapLoc, amount HeapAmount) (after *HeapStore, goals Goals, facts HeapFacts) {
	goals = Goals{s.NonNegative(amount), s.b.Le(amount.t, s.Held(l).t)}
	out := make([]HeapChunk, 0, len(s.chunks))
	still := amount.t
	for _, c := range s.chunks {
		share := s.b.Ite(s.same(c.Loc, l), s.heapMin(c.Amount.t, still), heapZero(s.b))
		nc := c
		nc.Amount = HeapAmount{t: s.b.Sub(c.Amount.t, share)}
		// For many cells, share is that of any index, and what the next chunk
		// still has to give depends on the cell at l.
		there, amount, _ := s.at(&c, l)
		still = s.b.Sub(still, s.b.Ite(there, s.heapMin(amount, still), heapZero(s.b)))
		if alive(&nc) {
			out = append(out, nc)
		}
	}
	return s.with(out), goals, nil
}

// Write is a store through l: every chunk at l gets amount 0 and keeps its
// old value for the frame only, then one chunk holds the full permission
// with the new value, so held(l) is exactly 1 afterwards, whatever else was
// at l. The goals, in order, are `0 <= 1` (trivial, for uniformity) and the
// write rule held(l) >= 1, evaluated before the write. [F3]
func (s *HeapStore) Write(l HeapLoc, value *logic.Term) (after *HeapStore, goals Goals, facts HeapFacts) {
	full := HeapFull(s.b)
	goals = Goals{s.NonNegative(full), s.b.Le(full.t, s.Held(l).t)}
	out := make([]HeapChunk, 0, len(s.chunks)+1)
	zero := HeapNone(s.b)
	for _, c := range s.chunks {
		same := s.same(c.Loc, l)
		nc := c
		nc.Amount = HeapAmount{t: s.b.Ite(same, zero.t, c.Amount.t)}
		if alive(&nc) {
			out = append(out, nc)
		}
	}
	if value == nil {
		value = s.freshValue(l)
	}
	return s.with(append(out, HeapChunk{Loc: l, Amount: full, Value: value})), goals, nil
}

// Read gives the value at l for a read. It makes ONE fresh constant v of
// the cell's sort and returns, for every chunk c that may be at l, the fact
//
//	same(c, l) && 0 < amount(c)  ==>  v == c.Value
//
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
	if c, one := s.onlyChunkAt(l); one && c.Amount.IsPositive() == HeapYes {
		return c.Value, nil, heldGoal, true
	}
	v := s.freshValue(l)
	any := false
	for k := range s.chunks {
		c := &s.chunks[k]
		there, amount, content := s.at(c, l)
		if isFalse(there) {
			continue
		}
		any = true
		facts = append(facts, s.b.Implies(s.b.And(there, s.b.Lt(heapZero(s.b), amount)), s.b.Eq(v, content)))
	}
	return v, facts, heldGoal, any
}

// ReadTerm is the value at l as ONE term, for a caller that has no state to
// add facts to (a Values handler):
//
//	Ite(c1 at l && 0 < amount(c1), value(c1),
//	Ite(c2 at l && 0 < amount(c2), value(c2),
//	… nothing(l)))
//
// over the chunks in order. The last case is one fixed function of the
// reference, of which nothing is known; it is no new constant, so that a read
// inside a quantifier can be closed over the index. It is reached only where
// nothing is held, and heldGoal, the read's own obligation 0 < held(l), is
// recorded before the value is used. Where two chunks at one location have
// equal values, which store.Facts states on the path, the term means the same
// as Read's implications.
func (s *HeapStore) ReadTerm(l HeapLoc) (term, heldGoal *logic.Term, ok bool) {
	held := s.Held(l)
	heldGoal = s.b.Lt(heapZero(s.b), held.t)
	if c, one := s.onlyChunkAt(l); one && c.Amount.IsPositive() == HeapYes {
		return c.Value, heldGoal, true
	}
	b := s.b
	nothing := b.Func("heap:nothing:"+l.Sort.String(), []*logic.Sort{heapRefSort()}, l.Sort)
	term = b.Apply(nothing, l.Ref.t)
	ok = false
	for k := len(s.chunks) - 1; k >= 0; k-- { // outermost is the first chunk
		c := &s.chunks[k]
		there, amount, content := s.at(c, l)
		if isFalse(there) {
			continue
		}
		ok = true
		guard := b.And(there, b.Lt(heapZero(b), amount))
		term = b.Ite(guard, content, term)
	}
	return term, heldGoal, ok
}

// onlyChunkAt is the one chunk whose location is SYNTACTICALLY l, when the
// store has exactly one such chunk and every other is syntactically apart.
func (s *HeapStore) onlyChunkAt(l HeapLoc) (*HeapChunk, bool) {
	var found *HeapChunk
	for k := range s.chunks {
		c := &s.chunks[k]
		same, _, _ := s.at(c, l)
		if same.Op() == logic.OpTrue && c.Many == nil {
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
// (the integrator's second review). Control control-frame-stale-value.
func (s *HeapStore) Facts(b *logic.Builder) []*logic.Term {
	var out []*logic.Term
	one := HeapFull(b)
	nilRef := HeapNilRef(b).t
	positive := func(a HeapAmount) *logic.Term { return b.Lt(heapZero(b), a.t) }
	for k := range s.chunks {
		// Each fact is one for every index of the chunk, if it has any.
		c, when := &s.chunks[k], b.True()
		if c.Many != nil {
			when = c.Many.When
		}
		l := c.Loc
		held := s.Held(l).t
		say := func(fact *logic.Term) { out = append(out, heapForall(b, c, fact)) }
		say(b.Implies(when, b.Le(held, one.t)))
		say(b.Implies(b.And(when, b.Lt(heapZero(b), held)), b.Not(b.Eq(l.Ref.t, nilRef))))
		if c.Value == nil || c.Amount.IsPositive() == HeapNo {
			continue
		}
		for j := range s.chunks {
			if j == k || s.chunks[j].Value == nil || s.chunks[j].Amount.IsPositive() == HeapNo {
				continue
			}
			there, amount, value := s.at(&s.chunks[j], l)
			if isFalse(there) { // also for values of two sorts, which have no equation
				continue
			}
			premise := b.And(when, positive(c.Amount), positive(HeapAmount{t: amount}), there)
			say(b.Implies(premise, b.Eq(c.Value, value)))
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
		sb.WriteString("chunk{ref=" + c.Loc.Ref.t.Key() + ";amount=" + c.Amount.t.Key() + ";")
		if c.Value != nil {
			sb.WriteString("value=" + c.Value.Key())
		}
		if c.Many != nil {
			sb.WriteString(";when=" + c.Many.When.Key())
		}
		sb.WriteString("}")
	}
	return sb.String()
}

// empty is the store that holds nothing (jumpStore).
func (s *HeapStore) empty() jumpStore { return HeapEmpty(s.b) }

// Sum is the store that holds what both s and other do, and the facts that
// follow from holding both in one execution. Only a frame is added, never
// another path (INTEGRATION.md section 4). The sum is the two lists: Held
// ranges over every chunk by term equality, so a location both hold is
// already summed. The facts are section 3 for the result, with the value
// rule on each chunk's OWN amount: the frame's chunk for a location the
// loop gave away has amount 0 and keeps its old value only for the frame,
// so it is related to nothing. This is the whole of add, with no executor:
// the tests call it, and add is its jumpStore face.
func (s *HeapStore) Sum(b *logic.Builder, other *HeapStore) (*HeapStore, []*logic.Term) {
	sum := s.with(append(slices.Clip(s.chunks), other.chunks...))
	return sum, sum.Facts(b)
}

// add is jumpStore's join of a frame with what a body leaves. The facts
// come back as conditions for the executor to know.
func (s *HeapStore) add(r *jumpRun, other jumpStore) (jumpStore, []sliceBool) {
	o, ok := other.(*HeapStore)
	if !ok {
		r.stop(unsupported(token.Position{}, "the heap store was added to a store of another lane"))
		return s, nil
	}
	sum, facts := s.Sum(r.logic(), o)
	var known []sliceBool
	for _, f := range facts {
		known = append(known, termBool(f))
	}
	return sum, known
}
