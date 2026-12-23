package smt

import (
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Datatypes. Every term that is not a constructor application says which
// constructor made it. Its parts are named only where the query or the present
// candidate needs them, since naming all would never end for a recursive type.

// defineData is called for each term of a datatype.
func (e *engine) defineData(t *logic.Term) error {
	if t.Op() == logic.OpData {
		return nil // Is and Field of it are decided by the builder
	}
	b := e.b
	var is []*logic.Term
	for _, c := range t.Sort().Constructors() {
		x := b.Is(t, c.Name)
		for _, y := range is {
			if err := e.assert(b.Not(b.And(x, y))); err != nil {
				return err
			}
		}
		is = append(is, x)
	}
	return e.assert(b.Or(is...))
}

// sameData says that x and y are both made by con from equal parts.
func (e *engine) sameData(x, y *logic.Term, con string) *logic.Term {
	b := e.b
	all := []*logic.Term{b.Is(x, con), b.Is(y, con)}
	for _, c := range x.Sort().Constructors() {
		if c.Name != con {
			continue
		}
		for _, f := range c.Fields {
			all = append(all, b.Eq(b.Field(x, con, f.Name), b.Field(y, con, f.Name)))
		}
	}
	return b.And(all...)
}

// defineDataEq relates an equality with a constructor application to the parts.
// The builder has already split one between two applications.
func (e *engine) defineDataEq(t, x, y *logic.Term) error {
	if y.Op() == logic.OpData {
		x, y = y, x
	}
	if x.Op() != logic.OpData {
		return nil
	}
	return e.assert(e.b.Iff(t, e.sameData(x, y, x.Con())))
}

// smaller states that the direct parts which t names are of lower rank.
func (e *engine) smaller(t *logic.Term) error {
	b := e.b
	switch t.Op() {
	case logic.OpData:
		for _, a := range t.Args() {
			if a.Sort().Kind() == logic.KindData {
				if err := e.assert(b.Lt(b.Rank(a), b.Rank(t))); err != nil {
					return err
				}
			}
		}
	case logic.OpField:
		if t.Sort().Kind() == logic.KindData {
			whole := t.Args()[0]
			return e.assert(b.Implies(b.Is(whole, t.Con()), b.Lt(b.Rank(t), b.Rank(whole))))
		}
	}
	return nil
}

// ranks gives every rank in the candidate its relation to the ranks of the
// values around it that some term names. A constructor with a part of a
// datatype has a rank of at least 1, also if no term names that part.
func (e *engine) ranks() error {
	for _, t := range e.old() {
		if t.Op() != logic.OpRank {
			continue
		}
		x := t.Args()[0]
		near, _ := e.partsOf(e.class(x))
		for _, o := range append(near, e.members(x)...) {
			if err := e.smaller(o); err != nil {
				return err
			}
		}
		for _, c := range x.Sort().Constructors() {
			if slices.ContainsFunc(c.Fields, func(f logic.Field) bool { return f.Sort.Kind() == logic.KindData }) {
				if err := e.assert(e.b.Implies(e.b.Is(x, c.Name), e.b.Le(e.b.Int(1), t))); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// partsOf lists the terms which name a direct part, of a datatype itself, of
// the value of a class: applications, and fields of the right constructor.
func (e *engine) partsOf(class int) (named []*logic.Term, parts []int) {
	for _, n := range e.cc.members[class] {
		o := e.terms[n]
		if o.Op() == logic.OpData {
			for _, a := range o.Args() {
				if a.Sort().Kind() == logic.KindData {
					named, parts = append(named, o), append(parts, e.class(a))
				}
			}
		}
		for _, r := range e.cc.reads[n] {
			f := e.terms[r]
			if f.Op() == logic.OpField && f.Sort().Kind() == logic.KindData && e.truth(e.b.Is(o, f.Con())) {
				named, parts = append(named, f), append(parts, e.class(f))
			}
		}
	}
	return named, parts
}

// acyclic refutes a candidate in which a value is a part of itself.
func (e *engine) acyclic() error {
	const open, closed = 1, 2
	state := make(map[int]int)
	var path []int
	var walk func(class int) (cycle []int)
	walk = func(class int) []int {
		state[class] = open
		path = append(path, class)
		_, parts := e.partsOf(class)
		for _, p := range parts {
			if state[p] == open {
				return slices.Clone(path[slices.Index(path, p):])
			}
			if state[p] == 0 {
				if c := walk(p); c != nil {
					return c
				}
			}
		}
		path = path[:len(path)-1]
		state[class] = closed
		return nil
	}
	for _, t := range e.old() {
		if t.Sort().Kind() != logic.KindData || state[e.class(t)] != 0 {
			continue
		}
		cycle := walk(e.class(t))
		if cycle == nil {
			continue
		}
		for _, class := range cycle {
			named, _ := e.partsOf(class)
			for _, x := range named {
				if err := e.smaller(x); err != nil {
					return err
				}
			}
		}
		return nil // the ranks along the cycle now contradict each other
	}
	return nil
}

// distinguish makes two values of a datatype differ somewhere if the candidate
// says that they differ but gives them one value.
func (e *engine) distinguish() error {
	for _, t := range e.old() {
		if t.Op() != logic.OpEq || e.truth(t) || t.Args()[0].Sort().Kind() != logic.KindData {
			continue
		}
		x, y := t.Args()[0], t.Args()[1]
		u, err := e.value(x)
		if err != nil {
			return err
		}
		v, err := e.value(y)
		if err != nil {
			return err
		}
		if u.Key() != v.Key() {
			continue
		}
		con, _, _ := u.Data()
		if err := e.assert(e.b.Implies(e.sameData(x, y, con), t)); err != nil {
			return err
		}
	}
	return nil
}

// buildData is the value of a class: that of an application in it, or the
// constructor which the candidate chose with the parts that some term names.
func (e *engine) buildData(t *logic.Term) (logic.Value, error) {
	s := t.Sort()
	for _, o := range e.members(t) {
		if o.Op() != logic.OpData {
			continue
		}
		parts := make([]logic.Value, len(o.Args()))
		for i, a := range o.Args() {
			v, err := e.value(a)
			if err != nil {
				return logic.Value{}, err
			}
			parts[i] = v
		}
		return logic.DataValue(s, o.Con(), parts), nil
	}
	for _, c := range s.Constructors() {
		is := e.b.Is(t, c.Name)
		if !e.has(is) || !e.truth(is) {
			continue
		}
		parts := make([]logic.Value, len(c.Fields))
		for i, f := range c.Fields {
			parts[i] = logic.Default(f.Sort)
		}
		for _, o := range e.members(t) {
			for _, n := range e.cc.reads[e.node[o]] {
				f := e.terms[n]
				if f.Op() != logic.OpField || f.Con() != c.Name {
					continue
				}
				v, err := e.value(f)
				if err != nil {
					return logic.Value{}, err
				}
				parts[f.Part()] = v
			}
		}
		return logic.DataValue(s, c.Name, parts), nil
	}
	return logic.Value{}, &stop{CauseIncomplete, "no constructor was chosen for " + t.String()}
}
