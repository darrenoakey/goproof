// Package lia decides conjunctions of supported integer linear inequalities.
// Values are mathematical integers. Exact rational elimination and integer
// branch-and-bound may hit resource limits; that is Unknown, never UNSAT.
package lia

import (
	"context"
	"fmt"
	"math/big"
	"time"

	"github.com/darrenoakey/goproof/solver"
)

const (
	maxVariables   = 24
	maxConstraints = 2_048
	maxSize        = 4_096
	maxRows        = 8_192
	maxSteps       = 120_000
	maxDepth       = 96
	maxTime        = 5 * time.Second
)

// Inequality is sum(Coeff[i]*x[i]) <= Bound. A nil coefficient is zero;
// a nil Bound is invalid. Do not mutate its integers while Solve is running.
// Variable indices in a constraint are zero-based and dense.
type Inequality struct {
	Coeff []*big.Int
	Bound *big.Int
}

// Model is an immutable complete assignment to all declared variables.
type Model struct{ values []*big.Int }

// Value returns an independent copy of a variable's exact value.
func (m Model) Value(index int) (*big.Int, bool) {
	if index < 0 || index >= len(m.values) {
		return nil, false
	}
	return new(big.Int).Set(m.values[index]), true
}

// Result carries a model only for SAT, and the zero value is Unknown.
type Result struct {
	Status solver.Status
	Model  Model
}

// Solve decides a conjunction of inequalities. Strict integer comparisons
// can be represented using -1; equality uses two opposite inequalities.
// Solves are independently bounded by context and internal complexity caps.
// An error always has Unknown status; absence of a model is not proof of
// impossibility. There is no artificial lower or upper bound on variables.
func Solve(ctx context.Context, variables int, constraints []Inequality) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, maxTime)
	defer cancel()
	if variables < 0 {
		return Result{}, fmt.Errorf("negative variable count")
	}
	if variables > maxVariables || len(constraints) > maxConstraints {
		return Result{}, solver.ErrLimit
	}
	e := &engine{ctx: ctx, left: maxSteps}
	rows := make([]row, 0, len(constraints))
	for _, c := range constraints {
		if err := e.step(1); err != nil {
			return Result{}, err
		}
		if c.Bound == nil || len(c.Coeff) != variables {
			return Result{}, fmt.Errorf("invalid linear inequality shape")
		}
		if c.Bound.BitLen() > maxSize {
			return Result{}, solver.ErrLimit
		}
		r := makeRow(variables)
		r.b.Set(c.Bound)
		for i, a := range c.Coeff {
			if a != nil {
				if a.BitLen() > maxSize {
					return Result{}, solver.ErrLimit
				}
				r.a[i].Set(a)
			}
		}
		r.primitive(true)
		rows = append(rows, r)
	}
	values, err := e.branch(variables, rows, 0)
	if err != nil {
		return Result{}, err
	}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	if values == nil {
		return Result{Status: solver.UNSAT}, nil
	}
	if err := replay(ctx, constraints, values); err != nil {
		return Result{}, err
	}
	return Result{Status: solver.SAT, Model: Model{values: values}}, nil
}

func replay(ctx context.Context, rows []Inequality, values []*big.Int) error {
	var sum, term big.Int
	for _, r := range rows {
		if err := ctx.Err(); err != nil {
			return err
		}
		sum.SetInt64(0)
		for i, v := range values {
			if r.Coeff[i] != nil {
				sum.Add(&sum, term.Mul(r.Coeff[i], v))
			}
		}
		if sum.Cmp(r.Bound) > 0 {
			return fmt.Errorf("integer linear model fails independent replay")
		}
	}
	return ctx.Err()
}
