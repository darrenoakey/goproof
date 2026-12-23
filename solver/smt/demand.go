package smt

import (
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// The stages below read the present candidate and add only what it lacks.
// They look at the terms known when the candidate was made: old() of them.

func (e *engine) old() []*logic.Term { return e.terms[:len(e.cc.root)] }

func (e *engine) class(t *logic.Term) int { return e.cc.root[e.node[t]] }

func (e *engine) members(t *logic.Term) []*logic.Term {
	ns := e.cc.members[e.class(t)]
	out := make([]*logic.Term, len(ns))
	for i, n := range ns {
		out[i] = e.terms[n]
	}
	return out
}

// witnesses names, once per term, the element or position that makes a false
// equality or inclusion false, or a true membership in a sequence true.
func (e *engine) witnesses() error {
	b := e.b
	for _, t := range e.old() {
		if e.witnessed[t] {
			continue
		}
		var fact *logic.Term
		xs := t.Args()
		switch t.Op() {
		case logic.OpEq:
			if e.truth(t) {
				continue
			}
			fact = e.difference(xs[0], xs[1])
		case logic.OpForall:
			if e.truth(t) {
				continue
			}
			fact = e.refuteForall(t)
		case logic.OpSetSubset, logic.OpBagSubset:
			if e.truth(t) {
				continue
			}
			w := b.Fresh("element", xs[0].Sort().Elem())
			fact = b.Lt(e.occurrences(xs[1], w), e.occurrences(xs[0], w))
		case logic.OpSeqHas:
			if !e.truth(t) {
				continue
			}
			w := b.Fresh("position", logic.IntSort())
			fact = b.And(e.within(xs[0], w), b.Eq(b.SeqAt(xs[0], w), xs[1]))
			t = b.Not(t)
		}
		if fact == nil {
			continue
		}
		if t.Op() == logic.OpNot {
			e.witnessed[t.Args()[0]] = true
		} else {
			e.witnessed[t] = true
		}
		if err := e.assert(b.Or(t, fact)); err != nil {
			return err
		}
	}
	return nil
}

// difference is implied by x != y for some values of its fresh constants. It
// is nil for sorts that need none.
func (e *engine) difference(x, y *logic.Term) *logic.Term {
	b, s := e.b, x.Sort()
	switch s.Kind() {
	case logic.KindSeq:
		w := b.Fresh("position", logic.IntSort())
		return b.Or(
			b.Not(b.Eq(b.SeqLen(x), b.SeqLen(y))),
			b.And(e.within(x, w), e.within(y, w), b.Not(b.Eq(b.SeqAt(x, w), b.SeqAt(y, w)))))
	case logic.KindSet:
		w := b.Fresh("element", s.Elem())
		return b.Not(b.Iff(b.SetHas(x, w), b.SetHas(y, w)))
	case logic.KindBag:
		w := b.Fresh("element", s.Elem())
		return b.Not(b.Eq(b.BagCount(x, w), b.BagCount(y, w)))
	case logic.KindArray:
		w := b.Fresh("key", s.Elem())
		return b.Not(b.Eq(b.Select(x, w), b.Select(y, w)))
	case logic.KindDict:
		w := b.Fresh("key", s.Elem())
		p, q := b.SetHas(b.DictKeys(x), w), b.SetHas(b.DictKeys(y), w)
		return b.Or(b.Not(b.Iff(p, q)), b.And(p, q, b.Not(b.Eq(b.DictGet(x, w), b.DictGet(y, w)))))
	}
	return nil
}

// options makes Some injective.
func (e *engine) options() error {
	first := make(map[int]*logic.Term)
	for _, t := range e.old() {
		if t.Op() != logic.OpSome {
			continue
		}
		o, ok := first[e.class(t)]
		if !ok {
			first[e.class(t)] = t
		} else if e.class(o.Args()[0]) != e.class(t.Args()[0]) {
			if err := e.assert(e.b.Implies(e.b.Eq(o, t), e.b.Eq(o.Args()[0], t.Args()[0]))); err != nil {
				return err
			}
		}
	}
	return nil
}

// itemsByClass lists, for each class of sequences, its known positions within
// range by value.
func (e *engine) itemsByClass() map[int]map[string]*logic.Term {
	out := make(map[int]map[string]*logic.Term)
	for _, t := range e.old() {
		if t.Op() != logic.OpSeqAt || !e.inRange(t.Args()[0], t.Args()[1]) {
			continue
		}
		c := e.class(t.Args()[0])
		if out[c] == nil {
			out[c] = make(map[string]*logic.Term)
		}
		if k := e.number(t.Args()[1]).RatString(); out[c][k] == nil {
			out[c][k] = t
		}
	}
	return out
}

func (e *engine) inRange(s, i *logic.Term) bool {
	x := e.number(i)
	return x.Sign() >= 0 && x.Cmp(e.number(e.b.SeqLen(s))) < 0
}

// positions carries every known position of a sequence to the terms which are
// built from it or equal to it. defineItem carries it on to their parts.
func (e *engine) positions() error {
	b := e.b
	have := make(map[*logic.Term]map[string]bool)
	for _, t := range e.old() {
		if t.Op() == logic.OpSeqAt {
			s := t.Args()[0]
			if have[s] == nil {
				have[s] = make(map[string]bool)
			}
			have[s][e.number(t.Args()[1]).RatString()] = true
		}
	}
	want := func(s, i *logic.Term) error {
		k := e.number(i).RatString()
		if !e.inRange(s, i) || have[s][k] {
			return nil
		}
		if have[s] == nil {
			have[s] = make(map[string]bool)
		}
		have[s][k] = true
		return e.register(b.SeqAt(s, i))
	}
	known := e.itemsByClass()
	from := func(s, source *logic.Term, shift func(*logic.Term) *logic.Term) error {
		at := known[e.class(source)]
		for _, k := range sortedText(at) {
			i := at[k].Args()[1]
			if shift != nil {
				i = shift(i)
			}
			if err := want(s, i); err != nil {
				return err
			}
		}
		return nil
	}
	for _, s := range e.old() {
		if s.Sort().Kind() != logic.KindSeq {
			continue
		}
		var err error
		switch xs := s.Args(); s.Op() {
		case logic.OpSeqLit, logic.OpSeqRange:
		case logic.OpSeqConcat:
			if err = from(s, xs[0], nil); err == nil {
				err = from(s, xs[1], func(i *logic.Term) *logic.Term { return b.Add(i, b.SeqLen(xs[0])) })
			}
		case logic.OpSeqTake, logic.OpSeqUpdate:
			err = from(s, xs[0], nil)
		case logic.OpSeqDrop:
			err = from(s, xs[0], func(i *logic.Term) *logic.Term { return b.Sub(i, e.skipped(s)) })
		default:
			continue
		}
		if err == nil {
			err = from(s, s, nil)
		}
		if err != nil {
			return err
		}
	}
	return nil
}

func sortedText[V any](m map[string]V) []string {
	ks := make([]string, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	slices.Sort(ks)
	return ks
}

// absences compares false memberships with the known items of a sequence.
func (e *engine) absences() error {
	known := e.itemsByClass()
	for _, t := range e.old() {
		if t.Op() != logic.OpSeqHas || e.truth(t) {
			continue
		}
		s, x := t.Args()[0], t.Args()[1]
		v, err := e.value(x)
		if err != nil {
			return err
		}
		at := known[e.class(s)]
		for _, k := range sortedText(at) {
			u, err := e.value(at[k])
			if err != nil {
				return err
			}
			if u.Key() != v.Key() {
				continue
			}
			i := at[k].Args()[1]
			if err := e.assert(e.b.Or(t, e.b.Not(e.within(s, i)), e.b.Not(e.b.Eq(e.b.SeqAt(s, i), x)))); err != nil {
				return err
			}
		}
	}
	return nil
}

// universe lists, by sort and value, the terms which may be elements of a set
// or multiset, or keys.
func (e *engine) universe() (map[string]map[string]*logic.Term, error) {
	converted := make(map[int]bool)
	for _, t := range e.old() {
		if t.Op() == logic.OpSeqToSet || t.Op() == logic.OpSeqToBag {
			converted[e.class(t.Args()[0])] = true
		}
	}
	out := make(map[string]map[string]*logic.Term)
	add := func(x *logic.Term) error {
		v, err := e.value(x)
		if err != nil {
			return err
		}
		s := x.Sort().String()
		if out[s] == nil {
			out[s] = make(map[string]*logic.Term)
		}
		if out[s][v.Key()] == nil {
			out[s][v.Key()] = x
		}
		return nil
	}
	for _, t := range e.old() {
		var xs []*logic.Term
		switch t.Op() {
		case logic.OpSetHas, logic.OpBagCount, logic.OpSeqHas, logic.OpDictGet, logic.OpDictPut, logic.OpSelect, logic.OpStore:
			xs = t.Args()[1:2]
		case logic.OpSetLit, logic.OpBagLit:
			xs = t.Args()
		case logic.OpSeqAt:
			if converted[e.class(t.Args()[0])] && e.inRange(t.Args()[0], t.Args()[1]) {
				xs = []*logic.Term{t}
			}
		}
		for _, x := range xs {
			if err := add(x); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}

// elements makes every set, multiset, array and dictionary say what it holds
// for every element or key of the universe.
func (e *engine) elements() error {
	b := e.b
	all, err := e.universe()
	if err != nil {
		return err
	}
	have := make(map[*logic.Term]map[string]*logic.Term)
	for _, t := range e.old() {
		switch t.Op() {
		case logic.OpSetHas, logic.OpBagCount, logic.OpSelect, logic.OpDictGet:
			v, err := e.value(t.Args()[1])
			if err != nil {
				return err
			}
			c := t.Args()[0]
			if have[c] == nil {
				have[c] = make(map[string]*logic.Term)
			}
			have[c][v.Key()] = t
		}
	}
	for _, c := range e.old() {
		kind := c.Sort().Kind()
		switch kind {
		case logic.KindSet, logic.KindBag, logic.KindArray, logic.KindDict:
		default:
			continue
		}
		xs := all[c.Sort().Elem().String()]
		for _, k := range sortedText(xs) {
			if have[c][k] != nil {
				continue
			}
			var err error
			switch x := xs[k]; kind {
			case logic.KindSet:
				err = e.register(b.SetHas(c, x))
			case logic.KindBag:
				err = e.register(b.BagCount(c, x))
			case logic.KindArray:
				err = e.register(b.Select(c, x))
			case logic.KindDict:
				if p := have[b.DictKeys(c)][k]; p != nil && e.truth(p) {
					err = e.register(b.DictGet(c, x))
				}
			}
			if err != nil {
				return err
			}
		}
	}
	return e.inclusions(all)
}

// inclusions holds a true inclusion against every element of the universe.
func (e *engine) inclusions(all map[string]map[string]*logic.Term) error {
	b := e.b
	for _, t := range e.old() {
		if t.Op() != logic.OpSetSubset && t.Op() != logic.OpBagSubset || !e.truth(t) {
			continue
		}
		s, u := t.Args()[0], t.Args()[1]
		xs := all[s.Sort().Elem().String()]
		for _, k := range sortedText(xs) {
			if err := e.assert(b.Implies(t, b.Le(e.occurrences(s, xs[k]), e.occurrences(u, xs[k])))); err != nil {
				return err
			}
		}
		if e.has(e.size(s)) && e.has(e.size(u)) {
			// Nothing of s is outside u. With the sizes of the difference and
			// the common part this gives |s| <= |u|, and s = u if they agree.
			none := b.Eq(e.size(e.minus(s, u)), b.Int(0))
			if err := e.assertAll(b.Implies(t, none), b.Implies(t, b.Le(e.size(s), e.size(u)))); err != nil {
				return err
			}
		}
	}
	return nil
}

// has reports whether the candidate gives t a value.
func (e *engine) has(t *logic.Term) bool {
	n, ok := e.node[t]
	return ok && n < len(e.cc.root)
}

// materialise names every item of each short sequence, so that its value and
// everything counted over it is explicit. Longer ones get default items in a
// model, which replay may then reject.
const materialised = 64

func (e *engine) materialise() error {
	known := e.itemsByClass()
	done := make(map[int]bool)
	for _, s := range e.old() {
		if s.Sort().Kind() != logic.KindSeq || done[e.class(s)] {
			continue
		}
		done[e.class(s)] = true
		n := e.number(e.b.SeqLen(s))
		if n.Cmp(big.NewRat(materialised, 1)) > 0 {
			continue
		}
		for i := range int(n.Num().Int64()) {
			at := e.b.Int(int64(i))
			if known[e.class(s)][at.Number().RatString()] == nil {
				if err := e.register(e.b.SeqAt(s, at)); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// counts holds the number of occurrences in a short sequence against its
// items.
func (e *engine) counts() error {
	b := e.b
	known := e.itemsByClass()
	for _, t := range e.old() {
		if t.Op() != logic.OpBagCount || t.Args()[0].Op() != logic.OpSeqToBag {
			continue
		}
		s, x := t.Args()[0].Args()[0], t.Args()[1]
		v, err := e.value(x)
		if err != nil {
			return err
		}
		length := e.number(b.SeqLen(s))
		at := known[e.class(s)]
		if !isInt(length, len(at)) {
			continue
		}
		n := 0
		for _, item := range at {
			u, err := e.value(item)
			if err != nil {
				return err
			}
			if u.Key() == v.Key() {
				n++
			}
		}
		if isInt(e.number(t), n) {
			continue
		}
		hits := make([]*logic.Term, len(at))
		for i := range hits {
			hits[i] = e.one(b.Eq(x, b.SeqAt(s, b.Int(int64(i)))))
		}
		same := b.Eq(b.SeqLen(s), b.Int(int64(len(at))))
		if err := e.assert(b.Implies(same, b.Eq(t, e.sum(hits)))); err != nil {
			return err
		}
	}
	return nil
}

// sizes holds each size against the elements known to be present: it is their
// sum, or there is one more element.
func (e *engine) sizes() error {
	b := e.b
	for _, t := range e.old() {
		if t.Op() != logic.OpSetCard && t.Op() != logic.OpBagCard {
			continue
		}
		m := t.Args()[0]
		for _, o := range e.members(m) {
			if o.Op() != logic.OpConst && !e.has(e.size(o)) {
				if err := e.register(e.size(o)); err != nil {
					return err
				}
			}
		}
		present, total, err := e.present(m)
		if err != nil {
			return err
		}
		if e.number(t).Cmp(total) == 0 {
			continue
		}
		xs := make([]*logic.Term, 0, len(present))
		for _, k := range sortedText(present) {
			xs = append(xs, present[k])
		}
		sum := e.distinctSum(xs, func(x *logic.Term) *logic.Term { return e.occurrences(m, x) })
		w := b.Fresh("element", m.Sort().Elem())
		more := b.And(b.Lt(b.Int(0), e.occurrences(m, w)), b.Not(e.among(w, xs)))
		if err := e.assertAll(b.Le(sum, t), b.Or(b.Le(t, sum), more)); err != nil {
			return err
		}
	}
	return nil
}

// present lists by value the elements of a set or multiset in the candidate,
// and the sum of their occurrences.
func (e *engine) present(m *logic.Term) (map[string]*logic.Term, *big.Rat, error) {
	out, total := make(map[string]*logic.Term), new(big.Rat)
	for _, o := range e.members(m) {
		for _, n := range e.cc.reads[e.node[o]] {
			t := e.terms[n]
			count := new(big.Rat)
			if t.Op() == logic.OpSetHas && e.truth(t) {
				count.SetInt64(1)
			} else if t.Op() == logic.OpBagCount {
				count.Set(e.number(t))
			}
			if count.Sign() <= 0 {
				continue
			}
			v, err := e.value(t.Args()[1])
			if err != nil {
				return nil, nil, err
			}
			if out[v.Key()] == nil {
				out[v.Key()] = t.Args()[1]
				total.Add(total, count)
			}
		}
	}
	return out, total, nil
}
