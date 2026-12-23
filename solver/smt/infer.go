package smt

import (
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// maxGroups bounds the alternative triggers inferred for one quantifier.
// Dropping some, like any choice of trigger, can only lose instances.
const maxGroups = 8

// triggersOf returns the triggers of a quantifier, or inferred ones if it has
// none. A variable which no trigger mentions is left to solutions.
func (e *engine) triggersOf(q *logic.Term) [][]*logic.Term {
	if len(q.Triggers()) > 0 {
		return q.Triggers()
	}
	if groups, ok := e.inferred[q]; ok {
		return groups
	}
	groups := covers(patterns(q))
	if len(groups[0]) != 0 && slices.ContainsFunc(q.Bound(), func(v *logic.Term) bool { return v.Sort().Kind() == logic.KindData }) {
		// A test such as Is(v, Nil) matches only values that some term names;
		// the empty group lets solutions name the constructor itself.
		groups = append(groups, nil)
	}
	e.inferred[q] = groups
	return groups
}

// patterns lists the applications and collection operations in the body that
// mention a variable of q and no variable bound within the body. One which
// contains another with the same variables is left out: s[parent(n)] gives
// parent(n).
func patterns(q *logic.Term) []*logic.Term {
	type visit struct {
		t      *logic.Term
		hidden int
	}
	var out, hidden []*logic.Term
	seen := make(map[visit]bool)
	var walk func(t *logic.Term)
	walk = func(t *logic.Term) {
		if t.Closed() || seen[visit{t, len(hidden)}] {
			return
		}
		seen[visit{t, len(hidden)}] = true
		if t.Op() == logic.OpForall {
			n := len(hidden)
			hidden = append(hidden, t.Bound()...)
			walk(t.Args()[0])
			hidden = hidden[:n]
			// Another quantifier may hide other variables at the same depth.
			clear(seen)
			return
		}
		for _, a := range t.Args() {
			walk(a)
		}
		switch t.Op() {
		case logic.OpSeqLit, logic.OpSetLit, logic.OpBagLit:
			return // rarely matched, and would hide the variable from solutions
		}
		if t.Op() != logic.OpApp && t.Op() < logic.OpSeqLit || slices.Contains(out, t) {
			return
		}
		for _, v := range t.Free() {
			if !slices.Contains(q.Bound(), v) || slices.Contains(hidden, v) {
				return
			}
		}
		for _, p := range out {
			if len(p.Free()) == len(t.Free()) && within(p, t) {
				return
			}
		}
		out = append(out, t)
	}
	walk(q.Args()[0])
	return out
}

// within reports whether p occurs in t outside its quantifiers.
func within(p, t *logic.Term) bool {
	if p == t {
		return true
	}
	return t.Op() != logic.OpForall && slices.ContainsFunc(t.Args(), func(a *logic.Term) bool { return within(p, a) })
}

// covers combines patterns into groups which mention every variable that any
// of them mentions, single patterns first. With no pattern there is one empty
// group.
func covers(ps []*logic.Term) [][]*logic.Term {
	var all []*logic.Term
	for _, p := range ps {
		for _, v := range p.Free() {
			if !slices.Contains(all, v) {
				all = append(all, v)
			}
		}
	}
	level := [][]*logic.Term{nil}
	var out [][]*logic.Term
	for range len(all) + 1 {
		var next [][]*logic.Term
		for _, g := range level {
			missing := slices.IndexFunc(all, func(v *logic.Term) bool {
				return !slices.ContainsFunc(g, func(p *logic.Term) bool { return slices.Contains(p.Free(), v) })
			})
			if missing < 0 {
				if out = append(out, g); len(out) == maxGroups {
					return out
				}
				continue
			}
			for _, p := range ps {
				if slices.Contains(p.Free(), all[missing]) && len(next) < maxGroups*maxGroups {
					next = append(next, append(slices.Clone(g), p))
				}
			}
		}
		level = next
	}
	return out
}

// complete extends a match to the variables which it does not bind. They get
// the closed terms at which a comparison or equality of the body changes its
// truth, as i does at 3 in i == 3 ==> p.
func (e *engine) complete(q *logic.Term, by map[*logic.Term]*logic.Term) []map[*logic.Term]*logic.Term {
	open := slices.IndexFunc(q.Bound(), func(v *logic.Term) bool { return by[v] == nil })
	if open < 0 {
		return []map[*logic.Term]*logic.Term{by}
	}
	var out []map[*logic.Term]*logic.Term
	body := e.b.Replace(q.Args()[0], by)
	// Any variable may be the one that the comparisons determine first.
	for _, v := range q.Bound()[open:] {
		if by[v] != nil {
			continue
		}
		for _, x := range e.solutions(body, v) {
			out = append(out, e.complete(q, extend(by, v, x))...)
			if len(out) > e.lim.Instances {
				return out // instantiate reports the limit
			}
		}
		if len(out) > 0 {
			break
		}
	}
	return out
}

func (e *engine) solutions(body, v *logic.Term) []*logic.Term {
	b := e.b
	var out []*logic.Term
	add := func(x *logic.Term) {
		if x.Closed() && !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	// at solves d = 0 for v, if its factor allows.
	at := func(d *logic.Term) (*logic.Term, bool) {
		k := big.NewRat(1, 1)
		if d.Op() == logic.OpLin {
			i := slices.Index(d.Args(), v)
			if i < 0 {
				return nil, false
			}
			k = d.Coefs()[i]
		} else if d != v {
			return nil, false
		}
		inverse := new(big.Rat).Inv(k)
		if v.Sort().Kind() == logic.KindInt && !inverse.IsInt() {
			return nil, false
		}
		return b.Sub(v, b.Scale(inverse, d)), true
	}
	seen := make(map[*logic.Term]bool)
	var walk func(t *logic.Term)
	walk = func(t *logic.Term) {
		if seen[t] || !slices.Contains(t.Free(), v) {
			return
		}
		seen[t] = true
		switch xs := t.Args(); t.Op() {
		case logic.OpIs:
			for _, k := range v.Sort().Constructors() {
				if xs[0] == v && k.Name == t.Con() && len(k.Fields) == 0 {
					add(b.Construct(v.Sort(), k.Name))
				}
			}
		case logic.OpEq:
			if xs[0].Sort().Numeric() {
				if x, ok := at(b.Sub(xs[0], xs[1])); ok {
					add(x)
				}
			} else if xs[0] == v {
				add(xs[1])
			} else if xs[1] == v {
				add(xs[0])
			}
		case logic.OpLe, logic.OpLt:
			if x, ok := at(xs[0]); ok {
				add(x)
				if v.Sort().Kind() == logic.KindInt { // the nearest values on both sides
					add(b.Add(x, b.Int(1)))
					add(b.Sub(x, b.Int(1)))
				}
			}
		}
		for _, a := range t.Args() {
			walk(a)
		}
	}
	walk(body)
	return out
}

// satisfied reports whether the candidate surely makes an instance true. Such
// an instance cannot refute it, and adding it would only create terms: the
// body 0 <= i && i+1 < len(s) ==> s[i] < s[i+1] would call for one item after
// another, past the end of s.
func (e *engine) satisfied(t *logic.Term) bool {
	v, known := e.settled(t)
	return known && v
}

func (e *engine) settled(t *logic.Term) (value, known bool) {
	if e.has(t) {
		return e.truth(t), true
	}
	xs := t.Args()
	switch t.Op() {
	case logic.OpNot:
		v, ok := e.settled(xs[0])
		return !v, ok
	case logic.OpAnd, logic.OpOr:
		all := true
		for _, x := range xs {
			v, ok := e.settled(x)
			if ok && v == (t.Op() == logic.OpOr) {
				return v, true
			}
			all = all && ok
		}
		return t.Op() == logic.OpAnd, all
	case logic.OpLe:
		return e.valued(xs[0]) && e.number(xs[0]).Sign() <= 0, e.valued(xs[0])
	case logic.OpLt:
		return e.valued(xs[0]) && e.number(xs[0]).Sign() < 0, e.valued(xs[0])
	case logic.OpEq:
		if xs[0].Sort().Numeric() && e.valued(xs[0]) && e.valued(xs[1]) {
			return e.number(xs[0]).Cmp(e.number(xs[1])) == 0, true
		}
	}
	return false, false
}

// valued reports whether every leaf of a number has a value.
func (e *engine) valued(t *logic.Term) bool {
	switch t.Op() {
	case logic.OpNum:
		return true
	case logic.OpLin, logic.OpToRat:
		return !slices.ContainsFunc(t.Args(), func(a *logic.Term) bool { return !e.valued(a) })
	}
	return e.has(t)
}

// idle describes the true quantifiers for which no instance can be chosen.
func (e *engine) idle() string {
	out := ""
	for _, q := range e.old() {
		if q.Op() != logic.OpForall || !e.truth(q) {
			continue
		}
		groups := e.triggersOf(q)
		if len(groups) == 1 && len(groups[0]) == 0 && len(e.complete(q, map[*logic.Term]*logic.Term{})) == 0 {
			out += "; no trigger or bound was found for the quantifier over " + q.Bound()[0].Name()
		}
	}
	return out
}
