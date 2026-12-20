// Package euf decides ground equality over uninterpreted sorts and functions
// with Boolean structure. It is exact for the encoded fragment within its
// resource budget. It does not combine equality with integer or heap theories.
package euf

import (
	"context"
	"fmt"
	"time"

	"github.com/darrenoakey/goproof/solver"
)

const (
	maxSorts       = 64
	maxSymbols     = 256
	maxTerms       = 1024
	maxArity       = 16
	maxAtoms       = 3072
	maxRefinements = 128
	maxSteps       = 1_000_000
)

// Term is a zero-based index into Formula.Terms. Application arguments must
// refer only to earlier terms, so terms are acyclic.
type Term int

// Signature declares a total function from Inputs to Output. A constant is
// a function of zero arguments. Sorts are numbered from 0 to Sorts-1.
type Signature struct {
	Inputs []int
	Output int
}

// Application refers to a signature and earlier, sort-compatible terms.
type Application struct {
	Symbol int
	Args   []Term
}

// Atom binds a positive one-based Boolean variable to the equality of two
// well-sorted ground terms. CNF signs specify equality versus disequality.
type Atom struct {
	Variable    solver.Literal
	Left, Right Term
}

// Formula is a finite ground problem. Free Boolean literals are allowed.
// Inputs are immutable for the duration of Find.
type Formula struct {
	Sorts   int
	Symbols []Signature
	Terms   []Application
	Atoms   []Atom
	Boolean solver.CNF
}

// Element is a model domain value. Index is local to Sort. Index 0 exists
// even for sorts with no ground terms; the default interpretation is arbitrary.
type Element struct{ Sort, Index int }

// Model gives a finite total interpretation. Equality of Go Element values
// corresponds to equality in the model, provided both elements came from it.
type Model struct {
	ground  []Element
	tables  map[key]Element
	symbols []Signature
	domain  []int
}

// Value returns the interpretation of a listed ground term.
func (m Model) Value(t Term) (Element, bool) {
	if t < 0 || int(t) >= len(m.ground) {
		return Element{}, false
	}
	return m.ground[t], true
}

// Apply interprets a well-typed tuple of domain elements, including unnamed
// tuples. Unobserved tuples map to a fixed element of the output sort.
func (m Model) Apply(symbol int, args ...Element) (Element, bool) {
	if symbol < 0 || symbol >= len(m.symbols) || len(args) != len(m.symbols[symbol].Inputs) {
		return Element{}, false
	}
	s := m.symbols[symbol]
	var k key
	k.symbol = symbol
	for i, v := range args {
		if v.Sort != s.Inputs[i] || v.Index < 0 || v.Index >= m.domain[v.Sort] {
			return Element{}, false
		}
		k.args[i] = v.Index
	}
	if v, known := m.tables[k]; known {
		return v, true
	}
	return Element{Sort: s.Output}, true
}

// Result exposes assignments only on SAT. UNSAT means every Boolean
// candidate contradicts the asserted clauses or ground congruence.
type Result struct {
	Status  solver.Status
	Boolean solver.Model
	Model   Model
}

// Find alternates SAT and sort-safe congruence closure. An invalid formula,
// excessive resource use, backend error or cancellation returns Unknown.
func Find(ctx context.Context, input Formula) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	sorts, err := validate(ctx, input)
	if err != nil {
		return Result{}, err
	}
	cnf := solver.CNF{Variables: input.Boolean.Variables, Clauses: append([][]solver.Literal(nil), input.Boolean.Clauses...)}
	steps := maxSteps
	for range maxRefinements + 1 {
		candidate, err := solver.Solve(ctx, cnf)
		if err != nil {
			return Result{}, err
		}
		if candidate.Status == solver.UNSAT {
			return Result{Status: solver.UNSAT}, nil
		}
		if candidate.Status != solver.SAT {
			return Result{}, fmt.Errorf("boolean solver did not decide")
		}
		m, conflict, err := theory(ctx, input, sorts, candidate.Model, &steps)
		if err != nil {
			return Result{}, err
		}
		if conflict == nil {
			if err := check(ctx, input, candidate.Model, m); err != nil {
				return Result{}, err
			}
			return Result{Status: solver.SAT, Boolean: candidate.Model, Model: m}, nil
		}
		cnf.Clauses = append(cnf.Clauses, conflict)
	}
	return Result{}, fmt.Errorf("ground equality theory refinements: %w", solver.ErrLimit)
}

func validate(ctx context.Context, f Formula) ([]int, error) {
	if f.Sorts < 0 || f.Boolean.Variables < 0 {
		return nil, fmt.Errorf("negative sort or Boolean variable count")
	}
	if f.Sorts > maxSorts || len(f.Symbols) > maxSymbols || len(f.Terms) > maxTerms || len(f.Atoms) > maxAtoms {
		return nil, solver.ErrLimit
	}
	valid := func(sort int) bool { return sort >= 0 && sort < f.Sorts }
	for i, s := range f.Symbols {
		if !valid(s.Output) || len(s.Inputs) > maxArity {
			return nil, fmt.Errorf("invalid function signature %d", i)
		}
		for _, k := range s.Inputs {
			if !valid(k) {
				return nil, fmt.Errorf("invalid sort in signature %d", i)
			}
		}
	}
	types := make([]int, len(f.Terms))
	for i, a := range f.Terms {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if a.Symbol < 0 || a.Symbol >= len(f.Symbols) {
			return nil, fmt.Errorf("unknown symbol of ground term %d", i)
		}
		s := f.Symbols[a.Symbol]
		if len(a.Args) != len(s.Inputs) {
			return nil, fmt.Errorf("bad arity of ground term %d", i)
		}
		for j, t := range a.Args {
			if t < 0 || int(t) >= i || types[t] != s.Inputs[j] {
				return nil, fmt.Errorf("bad argument %d of ground term %d", j, i)
			}
		}
		types[i] = s.Output
	}
	seen := make(map[solver.Literal]bool)
	for _, a := range f.Atoms {
		if a.Variable <= 0 || int(a.Variable) > f.Boolean.Variables || seen[a.Variable] {
			return nil, fmt.Errorf("invalid or duplicate atom variable %d", a.Variable)
		}
		seen[a.Variable] = true
		if a.Left < 0 || int(a.Left) >= len(types) || a.Right < 0 || int(a.Right) >= len(types) || types[a.Left] != types[a.Right] {
			return nil, fmt.Errorf("invalid or ill-sorted ground equality")
		}
	}
	return types, ctx.Err()
}
