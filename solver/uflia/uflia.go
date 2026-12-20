// Package uflia combines ground uninterpreted functions and linear integer
// arithmetic over shared terms. It is resource bounded and not a quantified
// SMT engine. Theory agreement is exact over unbounded mathematical integers.
package uflia

import (
	"context"
	"fmt"
	"math/big"
	"slices"
	"time"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
	"github.com/darrenoakey/goproof/solver/lia"
)

const (
	maxInts   = 14
	maxAtoms  = 512
	maxIssues = 160
)

// Formula declares ground terms, using sort 0 for Int and each remaining
// sort as uninterpreted. Every term of sort 0 corresponds to one coefficient
// position in Linear, in the order those terms occur in Ground.Terms. Ground
// equality atoms can refer to integers or to another well-sorted pair.
// Linear atoms and ground equality atoms must have disjoint Boolean variables.
// Every other Boolean variable is free. Keep all inputs immutable during Find.
type Formula struct {
	Ground euf.Formula
	Linear []lia.Atom
}

// Result contains a consistent model of both theories only on SAT. Ground
// maps abstract classes; use Integer for numeric terms rather than domain IDs.
// Boolean bindings in the caller's range use the original formula indices;
// higher indices may be internal arrangement variables.
type Result struct {
	Status  solver.Status
	Boolean solver.Model
	Ground  euf.Model
	ints    map[euf.Term]*big.Int
}

// Integer returns an independent copy of a numeric ground term's value.
func (r Result) Integer(t euf.Term) (*big.Int, bool) {
	v, ok := r.ints[t]
	if !ok {
		return nil, false
	}
	return new(big.Int).Set(v), true
}

type problem struct {
	cnf      solver.CNF
	ground   euf.Formula
	linear   lia.Formula
	shared   []euf.Term
	watched  []solver.Literal
	arranged []arrangement
}

// Find arranges all equalities between shared integer terms using guarded
// exact LIA constraints. Each theory checks the same propositional valuation.
// Only a refuted theory valuation is eliminated, and a theory timeout is not
// a conflict. The combined SAT model is checked again for agreement.
func Find(ctx context.Context, f Formula) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	p, err := compile(f)
	if err != nil {
		return Result{}, err
	}
	// Validate both full theories before any combined answer, even if the
	// propositional abstraction itself is contradictory. Their APIs do so
	// prior to searching, and an empty clause forces validation only.
	if err := p.validate(ctx); err != nil {
		return Result{}, err
	}
	if err := p.propagate(ctx, f.Ground.Boolean.Clauses, f.Linear); err != nil {
		return Result{}, err
	}
	// Before spending budget on an integer candidate, see whether the
	// arithmetic-implied equality lemmas already refute the ground theory.
	preview := p.ground
	preview.Boolean = p.cnf
	r, err := euf.Find(ctx, preview)
	if err != nil {
		return Result{}, err
	}
	if r.Status == solver.UNSAT {
		return Result{Status: solver.UNSAT}, nil
	}

	for range maxIssues {
		lp := p.linear
		lp.Boolean = p.cnf
		l, err := lia.Find(ctx, lp)
		if err != nil {
			return Result{}, err
		}
		if l.Status == solver.UNSAT {
			return Result{Status: solver.UNSAT}, nil
		}
		if l.Status != solver.SAT {
			return Result{}, fmt.Errorf("linear theory did not decide")
		}
		pins, avoid, err := p.pin(l.Boolean)
		if err != nil {
			return Result{}, err
		}
		gp := p.ground
		gp.Boolean.Clauses = pins
		g, err := euf.Find(ctx, gp)
		if err != nil {
			return Result{}, err
		}
		if g.Status == solver.UNSAT {
			// Numeric predicates are already correctly interpreted by LIA.
			// Only the selected ground equality arrangement caused this
			// congruence conflict; block it regardless of numeric atoms.
			p.cnf.Clauses = append(p.cnf.Clauses, avoid)
			continue
		}
		if g.Status != solver.SAT {
			return Result{}, fmt.Errorf("ground equality theory did not decide")
		}
		return agreed(ctx, p.shared, l.Boolean, l.Integers, g.Model)
	}
	return Result{}, fmt.Errorf("combined theory refinement budget: %w", solver.ErrLimit)
}

func compile(src Formula) (problem, error) {
	if src.Ground.Sorts <= 0 || src.Ground.Boolean.Variables < 0 {
		return problem{}, fmt.Errorf("combined theory needs sort 0 for Int and a valid Boolean domain")
	}
	if src.Ground.Boolean.Variables > 8_192 || len(src.Ground.Atoms)+len(src.Linear) > maxAtoms || len(src.Ground.Terms) > 1024 {
		return problem{}, solver.ErrLimit
	}
	// Validate against the original domain, before creating fresh atoms. An
	// out-of-range original literal must not accidentally bind an auxiliary.
	if len(src.Ground.Boolean.Clauses) > 4000 {
		return problem{}, solver.ErrLimit
	}
	literals := 0
	for _, c := range src.Ground.Boolean.Clauses {
		if len(c) > 40000-literals {
			return problem{}, solver.ErrLimit
		}
		literals += len(c)
		bound := int64(src.Ground.Boolean.Variables)
		for _, l := range c {
			v := int64(l)
			if v == 0 || v < -bound || v > bound {
				return problem{}, fmt.Errorf("invalid original Boolean literal %d", l)
			}
		}
	}

	p := problem{ground: src.Ground, linear: lia.Formula{Atoms: slices.Clone(src.Linear)}, cnf: src.Ground.Boolean}
	p.cnf.Clauses = slices.Clone(p.cnf.Clauses)
	p.ground.Atoms = slices.Clone(p.ground.Atoms)
	seen := make(map[solver.Literal]bool)
	for _, v := range src.Ground.Atoms {
		if seen[v.Variable] {
			return problem{}, fmt.Errorf("duplicate ground theory atom")
		}
		seen[v.Variable] = true
		p.watched = append(p.watched, v.Variable)
	}
	for _, v := range src.Linear {
		if seen[v.Variable] {
			return problem{}, fmt.Errorf("overlapping or duplicate linear theory atom")
		}
		seen[v.Variable] = true
		p.watched = append(p.watched, v.Variable)
	}
	for i, t := range src.Ground.Terms {
		if t.Symbol < 0 || t.Symbol >= len(src.Ground.Symbols) {
			return problem{}, fmt.Errorf("ground term symbol is out of range")
		}
		if src.Ground.Symbols[t.Symbol].Output == 0 {
			p.shared = append(p.shared, euf.Term(i))
		}
	}
	for _, v := range p.watched {
		if v <= 0 || int(v) > p.cnf.Variables {
			return problem{}, fmt.Errorf("theory atom is outside the input Boolean domain")
		}
	}
	p.linear.Integers = len(p.shared)
	if len(p.shared) > maxInts {
		return problem{}, solver.ErrLimit
	}
	p.addArrangement()
	p.ground.Boolean = solver.CNF{Variables: p.cnf.Variables}
	p.linear.Boolean = solver.CNF{Variables: p.cnf.Variables}
	return p, nil
}

func (p *problem) fresh() solver.Literal {
	p.cnf.Variables++
	v := solver.Literal(p.cnf.Variables)
	return v
}

type arrangement struct {
	eq     solver.Literal
	le, ge lia.Inequality
}

func (p *problem) addArrangement() {
	zero := big.NewInt(0)
	for i, a := range p.shared {
		for j, b := range p.shared[:i] {
			equal, ij, ji := p.fresh(), p.fresh(), p.fresh()
			c := make([]*big.Int, len(p.shared))
			d := make([]*big.Int, len(p.shared))
			c[i], c[j], d[j], d[i] = big.NewInt(1), big.NewInt(-1), big.NewInt(1), big.NewInt(-1)
			le, ge := lia.Inequality{Coeff: c, Bound: zero}, lia.Inequality{Coeff: d, Bound: zero}
			p.arranged = append(p.arranged, arrangement{eq: equal, le: le, ge: ge})
			p.linear.Atoms = append(p.linear.Atoms, lia.Atom{Variable: ij, Constraint: le}, lia.Atom{Variable: ji, Constraint: ge})
			p.ground.Atoms = append(p.ground.Atoms, euf.Atom{Variable: equal, Left: a, Right: b})
			p.cnf.Clauses = append(p.cnf.Clauses, []solver.Literal{-equal, ij}, []solver.Literal{-equal, ji}, []solver.Literal{equal, -ij, -ji})
		}
	}
}

func (p problem) validate(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	l := p.linear
	l.Boolean.Clauses = [][]solver.Literal{{}}
	if r, err := lia.Find(ctx, l); err != nil || r.Status != solver.UNSAT {
		if err != nil {
			return fmt.Errorf("validate linear constraints: %w", err)
		}
		return fmt.Errorf("linear validation returned %s", r.Status)
	}
	g := p.ground
	g.Boolean.Clauses = [][]solver.Literal{{}}
	if r, err := euf.Find(ctx, g); err != nil || r.Status != solver.UNSAT {
		if err != nil {
			return fmt.Errorf("validate ground terms: %w", err)
		}
		return fmt.Errorf("ground validation returned %s", r.Status)
	}
	return nil
}

func (p problem) pin(m solver.Model) ([][]solver.Literal, []solver.Literal, error) {
	units := make([][]solver.Literal, 0, len(p.ground.Atoms))
	avoid := make([]solver.Literal, 0, len(p.ground.Atoms))
	for _, atom := range p.ground.Atoms {
		l := atom.Variable
		b, ok := m.Value(l)
		if !ok {
			return nil, nil, fmt.Errorf("incomplete Boolean model")
		}
		if !b {
			l = -l
		}
		units = append(units, []solver.Literal{l})
		avoid = append(avoid, -l)
	}
	return units, avoid, nil
}

func agreed(ctx context.Context, shared []euf.Term, b solver.Model, l lia.Model, g euf.Model) (Result, error) {
	out := Result{Status: solver.SAT, Boolean: b, Ground: g, ints: make(map[euf.Term]*big.Int)}
	for i, a := range shared {
		v, ok := l.Value(i)
		x, xok := g.Value(a)
		if !ok || !xok {
			return Result{}, fmt.Errorf("combined model does not bind shared term")
		}
		for _, z := range shared[:i] {
			y, yok := g.Value(z)
			if !yok || (v.Cmp(out.ints[z]) == 0) != (x == y) {
				return Result{}, fmt.Errorf("integer and equality models disagree on shared terms")
			}
		}
		out.ints[a] = v
	}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	return out, nil
}

// Derive arrangements already forced by explicit numeric unit clauses. These
// lemmas shorten the Boolean search without guessing assignments or treating
// a failed local theory query as a conflict.
func (p *problem) propagate(ctx context.Context, clauses [][]solver.Literal, atoms []lia.Atom) error {
	index := make(map[solver.Literal]lia.Inequality, len(atoms))
	for _, a := range atoms {
		index[a.Variable] = a.Constraint
	}
	var premises []lia.Inequality
	for _, c := range clauses {
		if len(c) != 1 {
			continue
		}
		v := c[0]
		if v < 0 {
			a, ok := index[-v]
			if ok {
				premises = append(premises, opposite(a))
			}
		} else if a, ok := index[v]; ok {
			premises = append(premises, a)
		}
	}
	if len(premises) == 0 || len(premises) > 24 {
		return nil
	}
	minusOne := big.NewInt(-1)
	decide := func(extra ...lia.Inequality) bool {
		rs := append(premises[:len(premises):len(premises)], extra...)
		r, err := lia.Solve(ctx, p.linear.Integers, rs)
		return err == nil && r.Status == solver.UNSAT
	}
	for _, a := range p.arranged {
		if err := ctx.Err(); err != nil {
			return err
		}
		if decide(a.le, a.ge) {
			p.cnf.Clauses = append(p.cnf.Clauses, []solver.Literal{-a.eq})
			continue
		}
		strictlyLess := lia.Inequality{Coeff: a.le.Coeff, Bound: minusOne}
		strictlyGreater := lia.Inequality{Coeff: a.ge.Coeff, Bound: minusOne}
		if decide(strictlyLess) && decide(strictlyGreater) {
			p.cnf.Clauses = append(p.cnf.Clauses, []solver.Literal{a.eq})
		}
	}
	return ctx.Err()
}

func opposite(c lia.Inequality) lia.Inequality {
	v := lia.Inequality{Coeff: make([]*big.Int, len(c.Coeff)), Bound: new(big.Int).Sub(new(big.Int).Neg(c.Bound), big.NewInt(1))}
	for i, a := range c.Coeff {
		if a != nil {
			v.Coeff[i] = new(big.Int).Neg(a)
		}
	}
	return v
}
