package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Quantifiers. The shared checker types forall and exists; this file gives them a
// term. A quantifier whose body is a permission has no value and is refused.
//
// The body is evaluated once, for constants that nothing else mentions, in a
// state that is then thrown away. So an obligation of the body, such as an index
// in range, is recorded for arbitrary values under what the body has established
// by then, and no fact about the variables reaches the path. After that the
// constants become bound variables. docs/parity-lanes/solver/theories/RULES.md.

func init() {
	feAddLowering("theories", feLowering{Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
		"form:forall": thQuantifier,
		"form:exists": thQuantifier,
	}})
}

// thTermed is a value of another lane that has a term.
type thTermed interface{ term(r *jumpRun) *logic.Term }

// thTerm is the term of a value, or nil.
func thTerm(r *jumpRun, v any) *logic.Term {
	switch v := v.(type) {
	case sliceInt:
		return r.intTerm(v)
	case sliceBool:
		return r.boolTerm(v)
	case thTermed:
		return v.term(r)
	}
	return nil
}

func thQuantifier(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*feForm)
	stop := func(p token.Pos, format string, a ...any) any {
		r.stop(r.fail(p, format, a...))
		return sliceFalse
	}
	if feScalar(feTypeOf(r, x.Args[0])) != "bool" {
		return stop(x.Pos(), "a quantified permission is not modelled")
	}
	b := r.logic()
	from := thMark{names: r.terms.next, terms: b.Size()}
	inner := s
	var bound []*logic.Term
	for _, field := range x.Vars {
		for _, id := range field.Names {
			if id.Name == "_" {
				continue // no use of it, and every type has a value
			}
			c, next := thBound(r, id, field.Type, inner)
			if r.err != nil {
				return sliceFalse
			}
			if c == nil || c.Op() != logic.OpConst || slices.Contains(bound, c) || !from.isNew(c) {
				return stop(id.Pos(), "a quantifier over %s is not modelled", feTypeOf(r, field.Type))
			}
			bound, inner = append(bound, c), next
		}
	}
	// What the type says of a value, such as the range of a uint8.
	var typed []*logic.Term
	for _, f := range inner.facts[len(s.facts):] {
		typed = append(typed, r.boolTerm(f))
	}
	body := r.boolTerm(r.bool(x.Args[0], inner))

	// Triggers only guide the solver, so nothing has to be shown about them.
	points := len(r.points)
	var groups [][]*logic.Term
	triggers, _ := x.Extra.([][]ast.Expr)
	for _, t := range triggers {
		var g []*logic.Term
		for _, p := range t {
			v := thTerm(r, r.value(p, inner))
			if r.err != nil {
				return sliceFalse
			}
			if v == nil {
				return stop(p.Pos(), "this trigger is not modelled")
			}
			g = append(g, v)
		}
		groups = append(groups, g)
	}
	r.points = r.points[:points]
	if r.err != nil {
		return sliceFalse
	}

	q, err := thClose(r, from, bound, groups, b.And(typed...), body, x.Op == "exists")
	if err != nil {
		return stop(x.Pos(), "%v", err)
	}
	return termBool(q)
}

// thLosesType reports whether a bound variable of type t could take in values of another
// type. Gobra has a sort for each array type (SharedArrayComponentImpl.scala:61-71) and
// for each shape of a struct (SharedStructComponentImpl.scala:119-130). Here all pointers
// have one sort, and field_i is one function for all structs, so a quantifier over *S
// would also speak of every *T (review F41, P28), and one over [1]*int of every [1]*S
// (P29). So the types that keep their values apart are listed, and every other one, such
// as a pointer or a map at any depth, is refused. An interface keeps them apart, since
// its content has functions of its own for each type. seen has the ADTs that were asked.
func thLosesType(c *feCheck, t *feType, seen map[*thAdt]bool) bool {
	u := feUnder(feSingle(t))
	if feBad(u) {
		return true
	}
	if feIsInt(u) {
		return false
	}
	switch u.Kind {
	case "integer", "bool", "string", "perm", "interface", "domain", "chan":
		return false
	case "array", "seq", "set", "mset", "option":
		return thLosesType(c, u.Elem, seen)
	case "dict":
		return thLosesType(c, u.Key, seen) || thLosesType(c, u.Elem, seen)
	case "struct":
		return slices.ContainsFunc(u.Fields, func(f feFieldType) bool { return thLosesType(c, f.Type, seen) })
	case "adt":
		a := thAdtOf(c, t)
		if a == nil {
			return true
		}
		if seen[a] {
			return false
		}
		seen[a] = true
		for _, k := range a.cons {
			for _, f := range k.fields {
				if thLosesType(c, f.Type, seen) {
					return true
				}
			}
		}
		return false
	}
	return true
}

// thBound gives a bound variable a constant for its value, or nil. A constant that
// something is known of by r.define or r.meaning is refused: thClose takes the bounds
// of a type from the facts of the state, so that one would be missing in the
// quantifier, and as a premise of the facts that thFact closes. So is one whose type
// has less of a sort here than in Gobra: whatever binds a variable comes through here.
func thBound(r *jumpRun, id *ast.Ident, typ ast.Expr, s jumpState) (*logic.Term, jumpState) {
	b, t := r.logic(), feTypeOf(r, typ)
	var v any
	switch feScalar(t) {
	case "int":
		v = r.terms.fresh(id.Name)
	case "bool":
		v = termBool(b.Fresh(id.Name, logic.BoolSort()))
	default:
		l, ok := r.lowering.(feLowered)
		if !ok || feBad(t) || thLosesType(l.c, t, map[*thAdt]bool{}) {
			return nil, s
		}
		f := feLowerings.Fresh[l.c.kindOf(t)]
		if f == nil {
			return nil, s
		}
		v, s = f(r, id.Name, t, s)
	}
	c := thTerm(r, v)
	if c != nil && c.Op() == logic.OpConst {
		if _, defined := r.meaning[c.Name()]; defined {
			return nil, s
		}
	}
	s, _ = r.set(s, id.Name, v, id.Pos())
	return c, s
}

// thMark is a moment in a run. A constant made later is new.
type thMark struct{ names, terms int }

// isNew reports whether a constant was made after the mark. Names of sliceTerms
// end in # and a counter; a constant of Builder.Fresh starts with "!" and is made
// when it is first named. Any other name means the same wherever it occurs.
func (m thMark) isNew(c *logic.Term) bool {
	if strings.HasPrefix(c.Name(), "!") {
		return c.ID() > m.terms
	}
	if i := strings.LastIndexByte(c.Name(), '#'); i >= 0 {
		n, err := strconv.Atoi(c.Name()[i+1:])
		return err != nil || n > m.names
	}
	return false
}

// thClose turns constants into the variables of a quantifier.
//
// A constant that was made while the body was evaluated may depend on the bound
// ones, so it must not stay: as a constant it would have one value for all of
// theirs. One that names a term is replaced by that term. Any other, such as what
// was read from an unknown place, is refused. What r.always learned of the bound
// constants is closed too, by thCloseFacts.
func thClose(r *jumpRun, from thMark, bound []*logic.Term, groups [][]*logic.Term, typed, body *logic.Term, exists bool) (*logic.Term, error) {
	b := r.logic()
	expand := thExpand(r, from, bound)
	typed, err := expand(typed)
	if err != nil {
		return nil, err
	}
	if body, err = expand(body); err != nil {
		return nil, err
	}
	if err := thCloseFacts(r, from, bound, expand, typed); err != nil {
		return nil, err
	}
	var patterns [][]*logic.Term
	for _, g := range groups {
		var out []*logic.Term
		for _, p := range g {
			if p, err = expand(p); err != nil {
				return nil, err
			}
			if logic.IsPattern(p) {
				out = append(out, p)
			}
		}
		patterns = append(patterns, out)
	}

	level := max(thLevel(body), thLevel(typed))
	for _, g := range patterns {
		for _, p := range g {
			level = max(level, thLevel(p))
		}
	}
	vars, by := thVariables(b, level, bound)
	var triggers [][]*logic.Term
	for _, g := range patterns {
		for i := range g {
			g[i] = b.Abstract(g[i], by)
		}
		// Gobra accepts a bare variable as a trigger, which matches nothing here.
		// Without any other trigger the solver chooses.
		if logic.Covers(vars, g) {
			triggers = append(triggers, g)
		}
	}
	typed, body = b.Abstract(typed, by), b.Abstract(body, by)
	if err := b.Err(); err != nil {
		return nil, err
	}
	if exists {
		return b.Exists(vars, triggers, b.And(typed, body)), nil
	}
	return b.Forall(vars, triggers, b.Implies(typed, body)), nil
}

// thLevel is above the level of every quantifier in t: that in the names of its
// variables, which thFact may have moved out of an inner quantifier, or else the
// number of quantifiers inside each other.
func thLevel(t *logic.Term) int {
	seen := map[*logic.Term]int{}
	var walk func(*logic.Term) int
	walk = func(t *logic.Term) int {
		if n, ok := seen[t]; ok {
			return n
		}
		n := 0
		for _, a := range t.Args() {
			n = max(n, walk(a))
		}
		for _, g := range t.Triggers() {
			for _, p := range g {
				n = max(n, walk(p))
			}
		}
		if t.Op() == logic.OpForall {
			for _, v := range t.Bound() {
				at, _, _ := strings.Cut(v.Name(), ".")
				if k, err := strconv.Atoi(at); err == nil {
					n = max(n, k)
				}
			}
			n++
		}
		seen[t] = n
		return n
	}
	return walk(t)
}

// thExpand replaces every new constant that is not bound by what it names.
func thExpand(r *jumpRun, from thMark, bound []*logic.Term) func(*logic.Term) (*logic.Term, error) {
	b := r.logic()
	named := map[*logic.Term]*logic.Term{}
	var expand func(t *logic.Term) (*logic.Term, error)
	expand = func(t *logic.Term) (*logic.Term, error) {
		by := map[*logic.Term]*logic.Term{}
		for _, c := range thConstants(t) {
			if !from.isNew(c) || slices.Contains(bound, c) {
				continue
			}
			if named[c] == nil {
				m, ok := r.meaning[c.Name()]
				if !ok {
					return nil, fmt.Errorf("a value within a quantifier that is not a function of its variables")
				}
				says := r.boolTerm(m)
				var d *logic.Term
				// What r.define says of a constant of Builder.Fresh may hold for
				// several values of it; only an equation names one.
				if !strings.HasPrefix(c.Name(), "!") || says.Op() == logic.OpEq {
					d = thSolve(b, says, c)
				}
				if d == nil {
					return nil, fmt.Errorf("a division or another value within a quantifier that has no term")
				}
				d, err := expand(d) // what it names was made before it
				if err != nil {
					return nil, err
				}
				named[c] = d
			}
			by[c] = named[c]
		}
		if len(by) == 0 {
			return t, r.err
		}
		return b.Abstract(t, by), r.err
	}
	return expand
}

// thConstants lists the constants in t, also those in triggers.
func thConstants(t *logic.Term) []*logic.Term {
	var out []*logic.Term
	seen := map[*logic.Term]bool{}
	var walk func(*logic.Term)
	walk = func(t *logic.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Op() == logic.OpConst {
			out = append(out, t)
		}
		for _, a := range t.Args() {
			walk(a)
		}
		for _, g := range t.Triggers() {
			for _, p := range g {
				walk(p)
			}
		}
	}
	walk(t)
	return out
}

// thSolve is the value that a definition gives to the integer c, or nil. A
// definition of a sliceTerms name holds for exactly one value of it, whatever
// the rest is. So c == t gives t; and (P && c == t) || (Q && c == u) gives t where
// P holds and otherwise u, since then the second part has to hold.
func thSolve(b *logic.Builder, d, c *logic.Term) *logic.Term {
	switch d.Op() {
	case logic.OpEq:
		if !c.Sort().Equal(d.Args()[0].Sort()) || !c.Sort().Numeric() {
			return nil
		}
		zero := b.Sub(d.Args()[0], d.Args()[1])
		k := big.NewRat(1, 1)
		if zero != c {
			i := slices.Index(zero.Args(), c)
			if zero.Op() != logic.OpLin || i < 0 {
				return nil
			}
			k = zero.Coefs()[i]
		}
		if new(big.Rat).Abs(k).Cmp(big.NewRat(1, 1)) != 0 {
			return nil
		}
		t := b.Sub(c, b.Scale(k, zero)) // k is its own inverse
		if slices.Contains(thConstants(t), c) {
			return nil
		}
		return t
	case logic.OpOr:
		if len(d.Args()) != 2 {
			return nil
		}
		when, then := thCase(b, d.Args()[0], c)
		_, other := thCase(b, d.Args()[1], c)
		if then == nil || other == nil {
			return nil
		}
		return b.Ite(when, then, other)
	}
	return nil
}

// thCase splits P && c == t into P and t.
func thCase(b *logic.Builder, d, c *logic.Term) (when, t *logic.Term) {
	parts := []*logic.Term{d}
	if d.Op() == logic.OpAnd {
		parts = d.Args()
	}
	var rest []*logic.Term
	for _, p := range parts {
		if !slices.Contains(thConstants(p), c) {
			rest = append(rest, p)
			continue
		}
		if t != nil || p.Op() != logic.OpEq {
			return nil, nil
		}
		if t = thSolve(b, p, c); t == nil {
			return nil, nil
		}
	}
	return b.And(rest...), t
}
