package front

// Quantified permission in the store: chunks for cells whose number is not
// known. RESOURCES.md section 11, Quantified permission; the design was
// reviewed as PROOFS2.md sections 12 and 14. The handlers are in
// raw_heap_quantified_lower.go.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// HeapMany makes a chunk one of many cells: Loc, Amount and Value are terms
// over the constants in Index, for whose values When says that there is a cell.
// Nothing outside of the chunk depends on these constants: at puts terms in
// their places, and heapForall makes them variables.
type HeapMany struct {
	Index []*logic.Term
	When  *logic.Term
	// inverse gives the index at which a reference is, one term for each of
	// Index. For a reference that is no cell of the chunk it is any value.
	inverse func(ref *logic.Term) []*logic.Term
	// exact is an inverse that needs no fact on the path.
	exact bool
}

// HeapQuantified is the chunk, still without a value, for
//
//	forall index :: when ==> acc(l, amount)
//
// The reference is an application that mentions every index, since it is the
// trigger of all that is known of the chunk; the caller has checked that.
func HeapQuantified(b *logic.Builder, index []*logic.Term, when *logic.Term, l HeapLoc, amount HeapAmount) HeapChunk {
	many := &HeapMany{Index: index, When: when}
	if fields, ok := heapUnderFields(index, l.Ref.t); ok {
		many.exact = true
		many.inverse = func(ref *logic.Term) []*logic.Term {
			for _, n := range fields { // the outermost first
				ref = b.Apply(heapRevFunc(b, n), ref)
			}
			return []*logic.Term{ref}
		}
		return HeapChunk{Loc: l, Amount: amount, Many: many}
	}
	inverses := make([]*logic.Func, len(index))
	for i, c := range index {
		inverses[i] = heapNewFunc(b, "inverse", c.Sort())
	}
	many.inverse = func(ref *logic.Term) []*logic.Term {
		out := make([]*logic.Term, len(inverses))
		for i, f := range inverses {
			out[i] = b.Apply(f, ref)
		}
		return out
	}
	return HeapChunk{Loc: l, Amount: amount, Many: many}
}

// heapUnderFields reports whether ref is a field, of a field and so on, of the
// only index, which is itself a reference: forall q *T :: acc(&q.x). Then rev
// gives the index back, without bounds. fields has the outermost one first.
func heapUnderFields(index []*logic.Term, ref *logic.Term) (fields []int, ok bool) {
	if len(index) != 1 {
		return nil, false
	}
	for ref != index[0] {
		if ref.Op() != logic.OpApp || len(ref.Args()) != 1 {
			return nil, false
		}
		name, is := strings.CutPrefix(ref.Name(), "heap:field:")
		n, err := strconv.Atoi(name)
		if !is || err != nil {
			return nil, false
		}
		fields, ref = append(fields, n), ref.Args()[0]
	}
	return fields, len(fields) != 0
}

// heapNewFunc is a function of a reference that nothing else has.
func heapNewFunc(b *logic.Builder, what string, out *logic.Sort) *logic.Func {
	unique := b.Fresh("heap:"+what, logic.IntSort()).Name()
	return b.Func("heap:"+what+":"+unique, []*logic.Sort{heapRefSort()}, out)
}

// heapForall is body for every index of the chunk, triggered by its reference.
// The constants of the chunk become variables; for a single cell body stays.
func heapForall(b *logic.Builder, c *HeapChunk, body *logic.Term) *logic.Term {
	if c.Many == nil {
		return body
	}
	ref := c.Loc.Ref.t
	vars, by := thVariables(b, max(thLevel(body), thLevel(ref)), c.Many.Index)
	return b.Forall(vars, [][]*logic.Term{{b.Abstract(ref, by)}}, b.Abstract(body, by))
}

// at is what a chunk says of the location l: whether one of its cells is
// there, and the amount and the value of that cell. For many cells that is the
// one at the index which the inverse gives, all indices at once; the test that
// its reference is l makes any other value of the inverse harmless. At the
// chunk's own reference it is the cell of that index.
func (s *HeapStore) at(c *HeapChunk, l HeapLoc) (there, amount, value *logic.Term) {
	if c.Many == nil {
		return s.same(c.Loc, l), c.Amount.t, c.Value
	}
	b := s.b
	switch {
	case !c.Loc.Sort.Equal(l.Sort):
		return b.False(), heapZero(b), c.Value
	case c.Loc.Ref.t == l.Ref.t:
		return c.Many.When, c.Amount.t, c.Value
	}
	by := map[*logic.Term]*logic.Term{}
	for i, k := range c.Many.inverse(l.Ref.t) {
		by[c.Many.Index[i]] = k
	}
	there = b.And(b.Abstract(c.Many.When, by), b.Eq(b.Abstract(c.Loc.Ref.t, by), l.Ref.t))
	if value = c.Value; value != nil {
		value = b.Abstract(value, by)
	}
	return there, b.Abstract(c.Amount.t, by), value
}

// inverted is the path fact that the inverse finds every cell of the chunk
// that has a positive amount: c && 0 < p ==> inv(ref) == index. Where permission
// is gained it is the injectivity that Gobra assumes, and where it is given up
// it may be assumed only after the goal of injectivity was recorded.
func (c *HeapChunk) inverted(b *logic.Builder) HeapFacts {
	if c.Many.exact {
		return nil // rev of a field, which HeapField states
	}
	var same []*logic.Term
	for i, k := range c.Many.inverse(c.Loc.Ref.t) {
		same = append(same, b.Eq(k, c.Many.Index[i]))
	}
	return HeapFacts{heapForall(b, c, b.Implies(b.And(c.Many.When, b.Lt(heapZero(b), c.Amount.t)), b.And(same...)))}
}

// InhaleAll adds a chunk of many cells. value is a term over its indices, or
// nil for a new function of the reference. The goal is 0 <= p for every index,
// to be recorded before the fact and the store's own facts are assumed.
func (s *HeapStore) InhaleAll(c HeapChunk, value *logic.Term) (*HeapStore, Goals, HeapFacts) {
	b := s.b
	if value == nil {
		value = b.Apply(heapNewFunc(b, "value", c.Loc.Sort), c.Loc.Ref.t)
	}
	c.Value = value
	goal := heapForall(b, &c, b.Implies(c.Many.When, s.NonNegative(c.Amount)))
	return s.with(append(slices.Clip(s.chunks), c)), Goals{goal}, c.inverted(b)
}

// ExhaleAll takes many cells. The goals, in order, are that different indices
// have different cells, and that the amount is held at each of them; the caller
// has checked that the amount is positive. For a wildcard the second is that
// something is held, and the amount is then a function of the reference that is
// less than what is held: one constant for all cells might not exist. The
// facts hold after the goals.
func (s *HeapStore) ExhaleAll(c HeapChunk, small bool) (after *HeapStore, goals Goals, facts HeapFacts) {
	b := s.b
	when, ref, held := c.Many.When, c.Loc.Ref.t, s.Held(c.Loc).t
	enough := b.Lt(heapZero(b), held)
	if small {
		c.Amount = HeapAmount{t: b.Apply(heapNewFunc(b, "wildcard", heapRat()), ref)}
		part := b.And(b.Lt(heapZero(b), c.Amount.t), b.Lt(c.Amount.t, held))
		facts = append(facts, heapForall(b, &c, b.Implies(when, part)))
	} else {
		enough = b.Le(c.Amount.t, held)
	}
	goals = Goals{c.injective(b), heapForall(b, &c, b.Implies(when, enough))}
	return s.without(&c), goals, append(facts, c.inverted(b)...)
}

// injective is that two indices with one reference are the same.
func (c *HeapChunk) injective(b *logic.Builder) *logic.Term {
	other := map[*logic.Term]*logic.Term{}
	all := slices.Clone(c.Many.Index)
	var same []*logic.Term
	for _, k := range c.Many.Index {
		other[k] = b.Fresh("heap:other", k.Sort())
		all, same = append(all, other[k]), append(same, b.Eq(k, other[k]))
	}
	ref := c.Loc.Ref.t
	ref2 := b.Abstract(ref, other)
	body := b.Implies(b.And(c.Many.When, b.Abstract(c.Many.When, other), b.Eq(ref, ref2)), b.And(same...))
	vars, by := thVariables(b, max(thLevel(body), thLevel(ref)), all)
	return b.Forall(vars, [][]*logic.Term{{b.Abstract(ref, by), b.Abstract(ref2, by)}}, b.Abstract(body, by))
}

// without takes the cells of c away, whose permission is known to be held. As
// in Exhale each chunk in turn gives min(its amount, what is still wanted), at
// its own reference. What is wanted is a function of the reference: that of c,
// less what the chunks before gave there.
func (s *HeapStore) without(c *HeapChunk) *HeapStore {
	b := s.b
	wanted := func(l HeapLoc) *logic.Term {
		there, amount, _ := s.at(c, l)
		return b.Ite(there, amount, heapZero(b))
	}
	out := make([]HeapChunk, 0, len(s.chunks))
	for k := range s.chunks {
		m := s.chunks[k]
		if !m.Loc.Sort.Equal(c.Loc.Sort) {
			out = append(out, m)
			continue
		}
		before := wanted
		wanted = func(l HeapLoc) *logic.Term {
			still := before(l)
			there, amount, _ := s.at(&m, l)
			return b.Sub(still, b.Ite(there, s.heapMin(amount, still), heapZero(b)))
		}
		left := m
		left.Amount = HeapAmount{t: b.Sub(m.Amount.t, s.heapMin(m.Amount.t, before(m.Loc)))}
		out = append(out, left)
	}
	return s.with(out)
}
