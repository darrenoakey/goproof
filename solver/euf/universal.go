package euf

import (
	"context"
	"fmt"
	"slices"
	"time"

	"github.com/darrenoakey/goproof/solver"
)

// Pattern is a well-sorted first-order term under a universal binder. When
// Variable is nonnegative it indexes Universal.Variables and Args must be
// empty. Otherwise use Variable -1 and construct an application of Symbol.
// Patterns reused as subterms are immutable and must not contain cycles.
type Pattern struct {
	Variable int
	Symbol   int
	Args     []*Pattern
}

// Equation is equality, or disequality when Negative is true.
type Equation struct {
	Left, Right *Pattern
	Negative    bool
}

// Universal states that every sort-correct binding of its Variables satisfies
// every CNF Clause. Clauses contain only equality and disequality between
// first-order UF patterns, not arithmetic or nested quantifiers. Empty
// clauses are false. Universally quantified axioms are asserted positively.
type Universal struct {
	Variables []int
	Clauses   [][]Equation
}

const (
	maxAxioms       = 16
	maxBinders      = 4
	maxPatterns     = 2_048
	maxInstances    = 2_048
	maxModelTuples  = 8_192
	maxPatternDepth = 32
)

// DecideUniversal adds verified ground instances of universally quantified
// axioms to a ground EUF query. UNSAT of that weakening is sound. A ground
// SAT assignment is promoted to SAT only after every axiom has been replayed
// on every relevant tuple of the finite total model. Instantiation is not a
// complete quantifier strategy: limits or an unmet axiom yield Unknown.
func DecideUniversal(ctx context.Context, base Formula, axioms []Universal) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	types, err := validate(ctx, base)
	if err != nil {
		return Result{}, err
	}
	if err := checkAxioms(base, axioms); err != nil {
		return Result{}, err
	}
	if len(axioms) == 0 {
		return Find(ctx, base)
	}
	return instantiate(ctx, base, types, axioms)
}

func checkAxioms(f Formula, axioms []Universal) error {
	if len(axioms) > maxAxioms {
		return solver.ErrLimit
	}
	budget := maxPatterns
	for _, a := range axioms {
		if len(a.Variables) > maxBinders || len(a.Clauses) > maxPatterns {
			return solver.ErrLimit
		}
		for _, s := range a.Variables {
			if s < 0 || s >= f.Sorts {
				return fmt.Errorf("invalid universal variable sort")
			}
		}
		for _, c := range a.Clauses {
			for _, lit := range c {
				left, err := patternSort(f, a.Variables, lit.Left, 0, &budget)
				if err != nil {
					return err
				}
				right, err := patternSort(f, a.Variables, lit.Right, 0, &budget)
				if err != nil {
					return err
				}
				if left != right {
					return fmt.Errorf("ill-sorted universal equality")
				}
			}
		}
	}
	return nil
}

func patternSort(f Formula, variables []int, p *Pattern, d int, budget *int) (int, error) {
	if d > maxPatternDepth || *budget <= 0 {
		return 0, solver.ErrLimit
	}
	*budget--
	if p == nil {
		return 0, fmt.Errorf("nil universal pattern")
	}
	if p.Variable >= 0 {
		if p.Variable >= len(variables) || len(p.Args) != 0 {
			return 0, fmt.Errorf("invalid reference to universal variable %d", p.Variable)
		}
		return variables[p.Variable], nil
	}
	if p.Variable != -1 || p.Symbol < 0 || p.Symbol >= len(f.Symbols) || len(p.Args) != len(f.Symbols[p.Symbol].Inputs) {
		return 0, fmt.Errorf("invalid universal function application")
	}
	s := f.Symbols[p.Symbol]
	for i, arg := range p.Args {
		typ, err := patternSort(f, variables, arg, d+1, budget)
		if err != nil {
			return 0, err
		}
		if typ != s.Inputs[i] {
			return 0, fmt.Errorf("ill-sorted universal function argument")
		}
	}
	return s.Output, nil
}

type expansion struct {
	formula Formula
	bySort  [][]Term
	terms   map[key]Term
	atoms   map[[2]Term]solver.Literal
}

func instantiate(ctx context.Context, f Formula, sorts []int, axioms []Universal) (Result, error) {
	x := expansion{formula: f, bySort: make([][]Term, f.Sorts), terms: make(map[key]Term), atoms: make(map[[2]Term]solver.Literal)}
	x.formula.Symbols = slices.Clone(f.Symbols)
	x.formula.Terms = slices.Clone(f.Terms)
	x.formula.Atoms = slices.Clone(f.Atoms)
	x.formula.Boolean.Clauses = slices.Clone(f.Boolean.Clauses)
	for i, s := range sorts {
		x.bySort[s] = append(x.bySort[s], Term(i))
		a := f.Terms[i]
		x.terms[appKey(a.Symbol, a.Args)] = Term(i)
	}
	for _, a := range f.Atoms {
		x.atoms[pair(a.Left, a.Right)] = a.Variable
	}
	for s, ts := range x.bySort {
		if len(ts) == 0 {
			// An uninterpreted sort is nonempty. Adding a fresh constant
			// contributes no constraint and cannot remove a model.
			fn := len(x.formula.Symbols)
			if fn >= maxSymbols || len(x.formula.Terms) >= maxTerms {
				return Result{}, solver.ErrLimit
			}
			x.formula.Symbols = append(x.formula.Symbols, Signature{Output: s})
			x.bySort[s] = append(ts, Term(len(x.formula.Terms)))
			x.formula.Terms = append(x.formula.Terms, Application{Symbol: fn})
		}
	}
	ground := slices.Clone(x.bySort)
	used := 0
	for _, a := range axioms {
		domains := make([][]Term, len(a.Variables))
		for i, s := range a.Variables {
			domains[i] = ground[s]
		}
		if err := tuples(ctx, domains, &used, maxInstances, func(args []Term) error { return x.emit(a, args) }); err != nil {
			return Result{}, err
		}
	}
	r, err := Find(ctx, x.formula)
	if err != nil || r.Status != solver.SAT {
		return r, err
	}
	if err := replayAxioms(ctx, r.Model, axioms); err != nil {
		return Result{}, err
	}
	// The countermodel is for the caller's signature, not the extra ground
	// constants, applications or SAT atoms used to instantiate patterns.
	r.Model.ground = r.Model.ground[:len(f.Terms)]
	r.Model.symbols = r.Model.symbols[:len(f.Symbols)]
	// Original Boolean variable indices are unchanged. The model may also
	// contain auxiliaries for the emitted ground instances.
	return r, nil
}

func appKey(fn int, args []Term) key {
	k := key{symbol: fn}
	for i, a := range args {
		k.args[i] = int(a)
	}
	return k
}

func pair(a, b Term) [2]Term {
	if a > b {
		a, b = b, a
	}
	return [2]Term{a, b}
}

func (x *expansion) ground(p *Pattern, substitution []Term) (Term, error) {
	if p.Variable >= 0 {
		return substitution[p.Variable], nil
	}
	args := make([]Term, len(p.Args))
	for i, a := range p.Args {
		var err error
		args[i], err = x.ground(a, substitution)
		if err != nil {
			return 0, err
		}
	}
	k := appKey(p.Symbol, args)
	if term, ok := x.terms[k]; ok {
		return term, nil
	}
	if len(x.formula.Terms) == maxTerms {
		return 0, solver.ErrLimit
	}
	v := Term(len(x.formula.Terms))
	x.terms[k] = v
	x.formula.Terms = append(x.formula.Terms, Application{Symbol: p.Symbol, Args: args})
	return v, nil
}

func (x *expansion) emit(ax Universal, tuple []Term) error {
	for _, clause := range ax.Clauses {
		if len(x.formula.Boolean.Clauses) > 8192 {
			return solver.ErrLimit
		}
		c := make([]solver.Literal, 0, len(clause))
		for _, lit := range clause {
			a, err := x.ground(lit.Left, tuple)
			if err != nil {
				return err
			}
			b, err := x.ground(lit.Right, tuple)
			if err != nil {
				return err
			}
			key := pair(a, b)
			v := x.atoms[key]
			if v == 0 {
				if len(x.formula.Atoms) >= maxAtoms || x.formula.Boolean.Variables >= 100_000 {
					return solver.ErrLimit
				}
				x.formula.Boolean.Variables++
				v = solver.Literal(x.formula.Boolean.Variables)
				x.atoms[key] = v
				x.formula.Atoms = append(x.formula.Atoms, Atom{Variable: v, Left: a, Right: b})
			}
			if lit.Negative {
				v = -v
			}
			c = append(c, v)
		}
		x.formula.Boolean.Clauses = append(x.formula.Boolean.Clauses, c)
	}
	return nil
}

func tuples[T any](ctx context.Context, domains [][]T, used *int, limit int, each func([]T) error) error {
	tuple := make([]T, len(domains))
	var run func(int) error
	run = func(i int) error {
		if err := ctx.Err(); err != nil {
			return err
		}
		if i == len(tuple) {
			*used++
			if *used > limit {
				return solver.ErrLimit
			}
			return each(tuple)
		}
		for _, value := range domains[i] {
			tuple[i] = value
			if err := run(i + 1); err != nil {
				return err
			}
		}
		return nil
	}
	return run(0)
}

func replayAxioms(ctx context.Context, m Model, axioms []Universal) error {
	used := 0
	for _, a := range axioms {
		domains := make([][]Element, len(a.Variables))
		for i, s := range a.Variables {
			for k := range m.domain[s] {
				domains[i] = append(domains[i], Element{Sort: s, Index: k})
			}
		}
		if err := tuples(ctx, domains, &used, maxModelTuples, func(values []Element) error {
			for _, c := range a.Clauses {
				ok := false
				for _, lit := range c {
					u, v := interpret(m, lit.Left, values), interpret(m, lit.Right, values)
					if (u == v) != lit.Negative {
						ok = true
						break
					}
				}
				if !ok {
					return fmt.Errorf("ground model did not satisfy a universally quantified axiom")
				}
			}
			return nil
		}); err != nil {
			return err
		}
	}
	return nil
}

func interpret(m Model, p *Pattern, values []Element) Element {
	if p.Variable >= 0 {
		return values[p.Variable]
	}
	args := make([]Element, len(p.Args))
	for i, a := range p.Args {
		args[i] = interpret(m, a, values)
	}
	v, _ := m.Apply(p.Symbol, args...) // validated arity/sorts and full domains
	return v
}
