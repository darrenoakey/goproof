package lia

import (
	"context"
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/solver"
)

const maxRefinements = 128

// Atom binds a positive one-based Boolean variable to the truth of a linear
// inequality. Each Boolean variable may have at most one binding. A variable
// without an Atom is an ordinary Boolean symbol.
type Atom struct {
	Variable   solver.Literal
	Constraint Inequality
}

// Formula is a quantifier-free Boolean combination of linear integer atoms
// in CNF. Boolean.Variables need not equal Integers. Neither atoms, clauses,
// nor their integer data may be mutated while Find is running.
type Formula struct {
	Integers int
	Boolean  solver.CNF
	Atoms    []Atom
}

// Assignment carries immutable integer and Boolean models on SAT only.
type Assignment struct {
	Status   solver.Status
	Integers Model
	Boolean  solver.Model
}

// Find checks a formula, alternating Boolean solving and exact theory
// checks. A valid UNSAT result means every candidate Boolean valuation is
// excluded by the original clauses or by impossible integer constraints.
// A theory checker that cannot decide a valuation does not exclude it.
func Find(ctx context.Context, f Formula) (Assignment, error) {
	ctx, cancel := context.WithTimeout(ctx, maxTime)
	defer cancel()
	if err := validateFormula(ctx, f); err != nil {
		return Assignment{}, err
	}
	cnf := solver.CNF{Variables: f.Boolean.Variables, Clauses: append([][]solver.Literal(nil), f.Boolean.Clauses...)}
	for i := 0; i <= maxRefinements; i++ {
		sat, err := solver.Solve(ctx, cnf)
		if err != nil {
			return Assignment{}, err
		}
		if sat.Status == solver.UNSAT {
			return Assignment{Status: solver.UNSAT}, nil
		}
		if sat.Status != solver.SAT {
			return Assignment{}, fmt.Errorf("boolean backend did not decide the formula")
		}
		rows := make([]Inequality, len(f.Atoms))
		nogood := make([]solver.Literal, len(f.Atoms))
		for j, a := range f.Atoms {
			if err := ctx.Err(); err != nil {
				return Assignment{}, err
			}
			value, known := sat.Model.Value(a.Variable)
			if !known {
				return Assignment{}, fmt.Errorf("boolean backend omitted a theory atom")
			}
			if value {
				rows[j], nogood[j] = a.Constraint, -a.Variable
			} else {
				rows[j], nogood[j] = negate(a.Constraint), a.Variable
			}
		}
		intResult, err := Solve(ctx, f.Integers, rows)
		if err != nil {
			return Assignment{}, err
		}
		switch intResult.Status {
		case solver.SAT:
			return Assignment{Status: solver.SAT, Integers: intResult.Model, Boolean: sat.Model}, nil
		case solver.UNSAT:
			cnf.Clauses = append(cnf.Clauses, nogood)
		default:
			return Assignment{}, fmt.Errorf("linear integer backend did not decide the constraints")
		}
	}
	return Assignment{}, fmt.Errorf("linear integer theory refinements: %w", solver.ErrLimit)
}

func validateFormula(ctx context.Context, f Formula) error {
	if f.Integers < 0 || f.Boolean.Variables < 0 {
		return fmt.Errorf("negative variable count")
	}
	if f.Integers > maxVariables || len(f.Atoms) > maxConstraints || len(f.Boolean.Clauses) > 4_096 {
		return solver.ErrLimit
	}
	seen := make(map[solver.Literal]bool, len(f.Atoms))
	for _, a := range f.Atoms {
		if err := ctx.Err(); err != nil {
			return err
		}
		if a.Variable < 1 || int(a.Variable) > f.Boolean.Variables || seen[a.Variable] {
			return fmt.Errorf("bad or duplicate theory atom variable %d", a.Variable)
		}
		seen[a.Variable] = true
		c := a.Constraint
		if len(c.Coeff) != f.Integers || c.Bound == nil {
			return fmt.Errorf("invalid linear atom")
		}
		// Validate every atom before accepting even a propositional UNSAT
		// verdict, and leave space to negate a bound precisely.
		if c.Bound.BitLen() >= maxSize {
			return solver.ErrLimit
		}
		for _, v := range c.Coeff {
			if v != nil && v.BitLen() > maxSize {
				return solver.ErrLimit
			}
		}
	}
	return ctx.Err()
}

func negate(c Inequality) Inequality {
	// not(sum <= k) iff -sum <= -k-1 because values are integers.
	b := new(big.Int).Neg(c.Bound)
	b.Sub(b, big.NewInt(1))
	r := Inequality{Coeff: make([]*big.Int, len(c.Coeff)), Bound: b}
	for i, a := range c.Coeff {
		if a != nil {
			r.Coeff[i] = new(big.Int).Neg(a)
		}
	}
	return r
}
