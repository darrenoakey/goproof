package front

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// absStore holds the predicate instances of one state. It is the "abs" store of
// jumpState and is never changed in place.
//
// Every amount in it is known not to be negative. Instances are compared by the
// values of their arguments, so what is held of one is a sum over all chunks.
// Unlike a location, an instance has no upper bound.
type absStore struct{ chunks []absChunk }

// absChunk is an amount of one instance. snap stands for the values the body
// had when it was folded: the value at place i of the body is a function of
// snap (see absRun.slot). Nothing is known about the snap of an instance that a
// contract gives, so only the facts of its body are known when it is unfolded.
type absChunk struct {
	pred         string
	args         []*logic.Term
	amount, snap *logic.Term
}

var absSnapshot = logic.Opaque("predicate snapshot")

func absStoreOf(s jumpState) absStore {
	a, _ := s.stores["abs"].(absStore)
	return a
}

func (a absStore) in(s jumpState) jumpState {
	stores := make(map[string]jumpStore, len(s.stores)+1)
	for lane, store := range s.stores {
		stores[lane] = store
	}
	stores["abs"] = a
	s.stores = stores
	return s
}

func (a absStore) key() string {
	var out strings.Builder
	for _, c := range a.chunks {
		fmt.Fprintf(&out, "%q(", c.pred)
		for _, x := range c.args {
			fmt.Fprintf(&out, "%q,", x.Key())
		}
		fmt.Fprintf(&out, ")%q%q;", c.amount.Key(), c.snap.Key())
	}
	return out.String()
}

func (a absStore) empty() jumpStore { return absStore{} }

// add is what a frame and what a loop left hold together. An instance of which
// both have some is one instance, so its body has the same values in both.
func (a absStore) add(r *jumpRun, other jumpStore) (jumpStore, []sliceBool) {
	more, ok := other.(absStore)
	if !ok {
		r.stop(fmt.Errorf("native front: predicate instances added to a store of another lane"))
		return a, nil
	}
	b, sum := r.logic(), a
	var facts []sliceBool
	for _, c := range more.chunks {
		var learned []*logic.Term
		sum, learned = sum.gain(b, c)
		for _, f := range learned {
			if f != b.True() {
				facts = append(facts, termBool(f))
			}
		}
	}
	return sum, facts
}

func absZero(b *logic.Builder) *logic.Term { return b.Rat(new(big.Rat)) }

// absKnown is the value of a constant amount, or nil.
func absKnown(t *logic.Term) *big.Rat {
	if t.Op() != logic.OpNum {
		return nil
	}
	return t.Number()
}

func absPositive(t *logic.Term) bool {
	n := absKnown(t)
	return n != nil && n.Sign() > 0
}

// is states that the chunk is an amount of pred(args).
func (c absChunk) is(b *logic.Builder, pred string, args []*logic.Term) *logic.Term {
	if c.pred != pred || len(c.args) != len(args) {
		return b.False()
	}
	same := make([]*logic.Term, len(args))
	for i, x := range args {
		same[i] = b.Eq(c.args[i], x)
	}
	return b.And(same...)
}

// held is how much of pred(args) the store has.
func (a absStore) held(b *logic.Builder, pred string, args []*logic.Term) *logic.Term {
	sum := absZero(b)
	for _, c := range a.chunks {
		sum = b.Add(sum, b.Ite(c.is(b, pred, args), c.amount, absZero(b)))
	}
	return sum
}

// gain adds a chunk. The facts say that instances held together, being equal,
// have equal bodies: what each holds of a location keeps its value from changing.
func (a absStore) gain(b *logic.Builder, c absChunk) (absStore, []*logic.Term) {
	if c.amount == absZero(b) {
		return a, nil
	}
	out := absStore{chunks: slices.Clone(a.chunks)}
	var facts []*logic.Term
	merged := false
	for i, m := range out.chunks {
		same := m.is(b, c.pred, c.args)
		if same == b.False() {
			continue
		}
		both := b.And(same, b.Lt(absZero(b), m.amount), b.Lt(absZero(b), c.amount))
		facts = append(facts, b.Implies(both, b.Eq(m.snap, c.snap)))
		if !merged && same == b.True() && absPositive(m.amount) && absPositive(c.amount) {
			out.chunks[i].amount = b.Add(m.amount, c.amount)
			merged = true
		}
	}
	if !merged {
		out.chunks = append(out.chunks, c)
	}
	return out, facts
}

// take removes amount of pred(args), which must be held. Each chunk in turn
// gives what it can; one that may or may not be the instance gives it only if
// it is.
func (a absStore) take(b *logic.Builder, pred string, args []*logic.Term, amount *logic.Term) absStore {
	var out absStore
	zero, left := absZero(b), amount
	for _, c := range a.chunks {
		same := c.is(b, pred, args)
		if same != b.False() && left != zero {
			given := b.Ite(same, b.Ite(b.Le(c.amount, left), c.amount, left), zero)
			c.amount, left = b.Sub(c.amount, given), b.Sub(left, given)
		}
		if c.amount != zero {
			out.chunks = append(out.chunks, c)
		}
	}
	return out
}

// snapshot is the snap of pred(args), of which something must be held.
func (a absStore) snapshot(b *logic.Builder, pred string, args []*logic.Term) (*logic.Term, []*logic.Term) {
	for _, c := range a.chunks {
		if absPositive(c.amount) && c.is(b, pred, args) == b.True() {
			return c.snap, nil
		}
	}
	snap := b.Fresh("snapshot", absSnapshot)
	var facts []*logic.Term
	for _, c := range a.chunks {
		if same := c.is(b, pred, args); same != b.False() {
			facts = append(facts, b.Implies(b.And(same, b.Lt(absZero(b), c.amount)), b.Eq(snap, c.snap)))
		}
	}
	return snap, facts
}
