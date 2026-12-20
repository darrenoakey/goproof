package uflia_test

import (
	"context"
	"errors"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
	"github.com/darrenoakey/goproof/solver/lia"
	"github.com/darrenoakey/goproof/solver/uflia"
)

func order(placesDistinct bool) uflia.Formula {
	// A routing label is a total uninterpreted function of an integer
	// delivery slot; labels need not be distinct on distinct slots.
	f := uflia.Formula{Ground: euf.Formula{
		Sorts:   2,
		Symbols: []euf.Signature{{Output: 0}, {Output: 0}, {Inputs: []int{0}, Output: 1}},
		Terms:   []euf.Application{{Symbol: 0}, {Symbol: 1}, {Symbol: 2, Args: []euf.Term{0}}, {Symbol: 2, Args: []euf.Term{1}}},
		Atoms:   []euf.Atom{{Variable: 1, Left: 2, Right: 3}},
		Boolean: solver.CNF{Variables: 3, Clauses: [][]solver.Literal{{2}, {3}}},
	}, Linear: []lia.Atom{
		{Variable: 2, Constraint: lia.Inequality{Coeff: []*big.Int{big.NewInt(1), big.NewInt(-1)}, Bound: big.NewInt(0)}},
		{Variable: 3, Constraint: lia.Inequality{Coeff: []*big.Int{big.NewInt(-1), big.NewInt(1)}, Bound: big.NewInt(0)}},
	}}
	if placesDistinct {
		f.Ground.Boolean.Clauses = append(f.Ground.Boolean.Clauses, []solver.Literal{-1})
	}
	return f
}

func TestIntegerEqualityForcesRoutingCongruence(t *testing.T) {
	f := order(true)
	if r, err := uflia.Find(context.Background(), f); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("same slot cannot have two labels: %s %v", r.Status, err)
	}
	f.Linear[0].Constraint.Bound.SetInt64(-1)
	f.Linear[1].Constraint.Bound.SetInt64(1)
	r, err := uflia.Find(context.Background(), f)
	if err != nil || r.Status != solver.SAT {
		t.Fatalf("distinct slots can have different labels: %s %v", r.Status, err)
	}
	x, xok := r.Integer(0)
	y, yok := r.Integer(1)
	a, aok := r.Ground.Value(2)
	b, bok := r.Ground.Value(3)
	if !xok || !yok || !aok || !bok || a == b || new(big.Int).Sub(y, x).Cmp(big.NewInt(1)) != 0 {
		t.Fatalf("bad model: slot %v -> %v, slot %v -> %v", x, a, y, b)
	}
	if _, ok := r.Integer(2); ok {
		t.Fatal("an uninterpreted routing label was reported as an integer")
	}
}

func TestGroundCongruenceConstrainsIntegerResults(t *testing.T) {
	f := order(false)
	// Change two equal labels into calls returning integers, then constrain
	// the outputs to differ by at least one unit despite equal inputs.
	f.Ground.Symbols[2].Output = 0
	f.Ground.Atoms = nil
	f.Ground.Boolean.Clauses = append(f.Ground.Boolean.Clauses, []solver.Literal{1})
	for i := range f.Linear {
		f.Linear[i].Constraint.Coeff = append(f.Linear[i].Constraint.Coeff, nil, nil)
	}
	f.Linear = append(f.Linear, lia.Atom{Variable: 1, Constraint: lia.Inequality{Coeff: []*big.Int{nil, nil, big.NewInt(1), big.NewInt(-1)}, Bound: big.NewInt(-1)}})
	if r, err := uflia.Find(context.Background(), f); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("equal inputs cannot have distinct result values: %s %v", r.Status, err)
	}
}

func TestInvalidAndCanceledAreNotUnsat(t *testing.T) {
	f := order(false)
	f.Ground.Atoms[0].Left = 0 // Int compared with arbitrary label
	f.Ground.Boolean.Clauses = [][]solver.Literal{{}}
	if r, err := uflia.Find(context.Background(), f); err == nil || r.Status != solver.Unknown {
		t.Fatalf("invalid input produced %s %v", r.Status, err)
	}
	f = order(false)
	f.Ground.Boolean.Clauses = append(f.Ground.Boolean.Clauses, []solver.Literal{4})
	if r, err := uflia.Find(context.Background(), f); err == nil || r.Status != solver.Unknown {
		t.Fatalf("invalid original literal must not bind an auxiliary: %s %v", r.Status, err)
	}

	f = order(false)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if r, err := uflia.Find(ctx, f); r.Status != solver.Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled combined theory produced %s %v", r.Status, err)
	}
}
