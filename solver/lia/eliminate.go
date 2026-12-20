package lia

import (
	"context"
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/solver"
)

type row struct {
	a []big.Int
	b big.Int
}

func makeRow(n int) row { return row{a: make([]big.Int, n)} }

// For an integer row, gcd(coefficients) divides every left-hand side;
// the bound may therefore be floored after division. In its rational
// projection this is only valid when the divisor also divides the bound.
func (r *row) primitive(integer bool) {
	var gcd big.Int
	if !integer {
		gcd.Abs(&r.b)
	}
	for i := range r.a {
		gcd.GCD(nil, nil, &gcd, &r.a[i])
		if gcd.IsInt64() && gcd.Int64() == 1 {
			return
		}
	}
	if gcd.Sign() != 0 {
		for i := range r.a {
			r.a[i].Quo(&r.a[i], &gcd)
		}
		r.b.Div(&r.b, &gcd)
	}
}

type engine struct {
	ctx  context.Context
	left int
}

func (e *engine) step(cost int) error {
	if err := e.ctx.Err(); err != nil {
		return err
	}
	if e.left < cost {
		return solver.ErrLimit
	}
	e.left -= cost
	return nil
}

func (e *engine) branch(n int, rows []row, depth int) ([]*big.Int, error) {
	if depth > maxDepth {
		return nil, fmt.Errorf("integer branch depth: %w", solver.ErrLimit)
	}
	x, err := e.feasible(n, rows)
	if err != nil || x == nil {
		return nil, err
	}
	v := make([]*big.Int, n)
	for i, r := range x {
		if r.IsInt() {
			v[i] = new(big.Int).Set(r.Num())
			continue
		}
		// Every integer is <= floor(r) or >= floor(r)+1.  The two
		// branches are disjoint, have no finite artificial cutoff, and
		// both must be refuted before returning UNSAT.
		floor := new(big.Int).Div(r.Num(), r.Denom())
		lo := makeRow(n)
		lo.a[i].SetInt64(1)
		lo.b.Set(floor)
		if solution, err := e.branch(n, with(rows, lo), depth+1); err != nil || solution != nil {
			return solution, err
		}
		hi := makeRow(n)
		hi.a[i].SetInt64(-1)
		hi.b.Neg(floor).Sub(&hi.b, big.NewInt(1))
		return e.branch(n, with(rows, hi), depth+1)
	}
	return v, nil
}

func with(rs []row, r row) []row {
	// Do not overwrite projected or sibling rows through a shared backing
	// slice; individual rows are immutable after initial normalization.
	return append(rs[:len(rs):len(rs)], r)
}

func (e *engine) feasible(n int, in []row) ([]*big.Rat, error) {
	rows := in
	stages := make([][]row, n)
	for k := n - 1; k >= 0; k-- {
		stages[k] = rows
		var err error
		rows, err = e.project(k, rows)
		if err != nil {
			return nil, err
		}
	}
	for i := range rows {
		if rows[i].b.Sign() < 0 {
			return nil, nil
		}
	}
	x := make([]*big.Rat, 0, n)
	for k, rs := range stages {
		a, err := e.reconstruct(k, rs, x)
		if err != nil {
			return nil, err
		}
		x = append(x, a)
	}
	return x, nil
}

func (e *engine) project(k int, in []row) ([]row, error) {
	if err := e.step(len(in) + 1); err != nil {
		return nil, err
	}
	var pos, neg []row
	out := make([]row, 0, len(in))
	for _, r := range in {
		switch r.a[k].Sign() {
		case 1:
			pos = append(pos, r)
		case -1:
			neg = append(neg, r)
		default:
			out = append(out, row{a: r.a[:k], b: r.b})
		}
	}
	if len(pos)*len(neg)+len(out) > maxRows {
		return nil, fmt.Errorf("linear projection rows: %w", solver.ErrLimit)
	}
	// Positive and negative rows form upper and lower bounds for x[k].
	// All pairs must be compatible; unconstrained directions need no pair.
	for _, up := range pos {
		for _, down := range neg {
			if err := e.step(k + 1); err != nil {
				return nil, err
			}
			r, err := combine(k, up, down)
			if err != nil {
				return nil, err
			}
			out = append(out, r)
		}
	}
	return out, nil
}

func combine(k int, up, down row) (row, error) {
	r := makeRow(k)
	var x, y, a, b, gcd big.Int
	a.Neg(&down.a[k])
	b.Set(&up.a[k])
	gcd.GCD(nil, nil, &a, &b)
	a.Quo(&a, &gcd)
	b.Quo(&b, &gcd)
	for i := range r.a {
		r.a[i].Add(x.Mul(&up.a[i], &a), y.Mul(&down.a[i], &b))
	}
	r.b.Add(x.Mul(&up.b, &a), y.Mul(&down.b, &b))
	r.primitive(false)
	if r.b.BitLen() > maxSize {
		return row{}, solver.ErrLimit
	}
	for i := range r.a {
		if r.a[i].BitLen() > maxSize {
			return row{}, solver.ErrLimit
		}
	}
	return r, nil
}

func (e *engine) reconstruct(k int, rs []row, fix []*big.Rat) (*big.Rat, error) {
	var lower, upper *big.Rat
	var a, partial big.Rat
	for _, r := range rs {
		if err := e.step(k + 1); err != nil {
			return nil, err
		}
		if r.a[k].Sign() == 0 {
			continue
		}
		bound := new(big.Rat).SetInt(&r.b)
		for i, value := range fix {
			bound.Sub(bound, partial.Mul(a.SetInt(&r.a[i]), value))
			if bound.Num().BitLen() > maxSize || bound.Denom().BitLen() > maxSize {
				return nil, solver.ErrLimit
			}
		}
		bound.Quo(bound, a.SetInt(&r.a[k]))
		if bound.Num().BitLen() > maxSize || bound.Denom().BitLen() > maxSize {
			return nil, solver.ErrLimit
		}
		if r.a[k].Sign() > 0 && (upper == nil || bound.Cmp(upper) < 0) {
			upper = bound
		}
		if r.a[k].Sign() < 0 && (lower == nil || bound.Cmp(lower) > 0) {
			lower = bound
		}
	}
	if lower != nil && upper != nil && lower.Cmp(upper) > 0 {
		return nil, fmt.Errorf("inconsistent exact linear reconstruction")
	}
	// Prefer an integer if possible. This minimizes subsequent splits; a
	// fractional solution is a relaxation model, never advertised as SAT.
	if lower != nil && lower.Sign() > 0 {
		var ceil big.Int
		ceil.Neg(lower.Num()).Div(&ceil, lower.Denom()).Neg(&ceil)
		rounded := new(big.Rat).SetInt(&ceil)
		if upper == nil || rounded.Cmp(upper) <= 0 {
			return rounded, nil
		}
		return lower, nil
	}
	if upper != nil && upper.Sign() < 0 {
		floor := new(big.Int).Div(upper.Num(), upper.Denom())
		rounded := new(big.Rat).SetInt(floor)
		if lower == nil || rounded.Cmp(lower) >= 0 {
			return rounded, nil
		}
		return upper, nil
	}
	return new(big.Rat), nil
}
