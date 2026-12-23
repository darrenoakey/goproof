package front

import (
	"fmt"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Facts about a value that depends on a bound variable. A handler gives them to
// r.always while the body of a quantifier is evaluated, for the constant that
// stands for the variable. They are true of every value, so they are closed over
// the variables like the body. Left with the constant they would be missing in the
// quantifier: it could be refuted, and its refute proved, although it holds
// (review F40 and P15).

// thCloseFacts closes every fact of r.always that names a constant made since the
// mark, and drops the open one. typed says what the types of the bound constants
// say of them; expand is that of thExpand. It fails if a fact cannot be closed,
// and the quantifier has to be refused then.
//
// A constant from before the mark stays: if it stands for the variable of an outer
// quantifier, that one closes the fact again.
func thCloseFacts(r *jumpRun, from thMark, bound []*logic.Term, expand func(*logic.Term) (*logic.Term, error), typed *logic.Term) error {
	var kept []sliceBool
	var closed []*logic.Term
	for _, f := range r.valid {
		t := r.boolTerm(f)
		if !slices.ContainsFunc(thConstants(t), from.isNew) {
			kept = append(kept, f)
			continue
		}
		t, err := expand(t)
		if err != nil {
			return err
		}
		if thUntyped(bound, t) {
			return fmt.Errorf("the length of an array that depends on a quantified variable is not modelled")
		}
		closed = append(closed, thFact(r.logic(), bound, typed, t))
	}
	r.valid = kept
	r.always(closed...)
	if err := r.logic().Err(); err != nil {
		return err
	}
	return r.err
}

// thUntyped reports whether t speaks of the length of an array that is reached from a
// bound constant other than an integer or a Boolean. The length comes from the Go type,
// [3]int in p *[3]int, but p is any reference here, so closed over p the fact would give
// every array that length, and false with it (review F41). An integer is harmless: in
// a[i] the type is that of a.
func thUntyped(bound []*logic.Term, t *logic.Term) bool {
	loses := func(c *logic.Term) bool {
		k := c.Sort().Kind()
		return k != logic.KindInt && k != logic.KindBool && slices.Contains(bound, c)
	}
	seen := map[*logic.Term]bool{}
	var walk func(*logic.Term) bool
	walk = func(t *logic.Term) bool {
		if seen[t] {
			return false
		}
		seen[t] = true
		if t.Op() == logic.OpApp && t.Name() == heapAlenName && slices.ContainsFunc(thConstants(t), loses) {
			return true
		}
		return slices.ContainsFunc(t.Args(), walk)
	}
	return walk(t)
}

// thFact is t for all values of the bound constants that it names. What the types
// say of them is a premise, since a handler may have used it. The guards of the
// body are not: a handler states only what is true without them. A part of typed
// about other variables is left out; every type has a value, so it holds for some.
func thFact(b *logic.Builder, bound []*logic.Term, typed, t *logic.Term) *logic.Term {
	named := thBoundIn(bound, t)
	if len(named) == 0 {
		return t
	}
	parts := []*logic.Term{typed}
	if typed.Op() == logic.OpAnd {
		parts = typed.Args()
	}
	used := make([]bool, len(parts))
	var premise []*logic.Term
	for more := true; more; {
		more = false
		for i, p := range parts {
			in := thBoundIn(bound, p)
			if used[i] || !slices.ContainsFunc(in, func(c *logic.Term) bool { return slices.Contains(named, c) }) {
				continue
			}
			used[i], more = true, true
			premise = append(premise, p)
			for _, c := range in {
				if !slices.Contains(named, c) {
					named = append(named, c)
				}
			}
		}
	}
	vars, by := thVariables(b, max(thLevel(t), thLevel(b.And(premise...))), named)
	// A fact that an inner quantifier closed becomes one over all variables, so
	// that a term which names both matches at once.
	for t.Op() == logic.OpForall {
		vars, t = append(vars, t.Bound()...), t.Args()[0]
	}
	var triggers [][]*logic.Term
	for _, p := range thAbout(t, named) {
		if p = b.Abstract(p, by); logic.Covers(vars, []*logic.Term{p}) {
			triggers = append(triggers, []*logic.Term{p})
		}
	}
	return b.Forall(vars, triggers, b.Abstract(b.Implies(b.And(premise...), t), by))
}

func thBoundIn(bound []*logic.Term, t *logic.Term) (out []*logic.Term) {
	in := thConstants(t)
	for _, c := range bound {
		if slices.Contains(in, c) {
			out = append(out, c)
		}
	}
	return out
}

// thVariables gives constants the variables that take their places. A name follows
// from the level and the place, so that equal quantifiers are one term. The level
// has to be that of what is quantified; then nothing inside is captured.
func thVariables(b *logic.Builder, level int, constants []*logic.Term) (vars []*logic.Term, by map[*logic.Term]*logic.Term) {
	by = map[*logic.Term]*logic.Term{}
	for i, c := range constants {
		v := b.Var(fmt.Sprintf("%d.%d %s", level, i, c.Sort()), c.Sort())
		vars, by[c] = append(vars, v), v
	}
	return vars, by
}

// thAbout lists the terms that a fact is about: the smallest applications that name
// all of the constants, such as the element a[i] in "the index of a[i] is i". As
// triggers they give the fact for each such term. If there is none, the solver
// chooses.
func thAbout(t *logic.Term, constants []*logic.Term) (out []*logic.Term) {
	seen := map[*logic.Term]bool{}
	var walk func(t *logic.Term) bool // whether one was found at or below t
	walk = func(t *logic.Term) bool {
		if found, ok := seen[t]; ok {
			return found
		}
		found := false
		if t.Op() != logic.OpForall {
			for _, a := range t.Args() {
				found = walk(a) || found
			}
			if !found && logic.IsPattern(t) && len(thBoundIn(constants, t)) == len(constants) {
				out, found = append(out, t), true
			}
		}
		seen[t] = found
		return found
	}
	walk(t)
	return out
}
