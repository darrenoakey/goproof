package lia_test

import (
	"context"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/lia"
)

func TestLinearBooleanShipmentAlternatives(t *testing.T) {
	// The two true atoms fix the order size at boxes*2 + crates*3 == 5.
	// The false <=0 alternatives require strictly positive box and crate
	// counts. The final clause represents escalation for a special order.
	f := lia.Formula{
		Integers: 2,
		Boolean:  solver.CNF{Variables: 6, Clauses: [][]solver.Literal{{1}, {2}, {-3}, {-4}, {5, 6}}},
		Atoms: []lia.Atom{
			{Variable: 1, Constraint: le(5, 2, 3)}, {Variable: 2, Constraint: le(-5, -2, -3)},
			{Variable: 3, Constraint: le(0, 1, 0)}, {Variable: 4, Constraint: le(0, 0, 1)},
			{Variable: 5, Constraint: le(-2, -1, 0)},
		},
	}
	r, err := lia.Find(context.Background(), f)
	if err != nil || r.Status != solver.SAT {
		t.Fatalf("want feasible shipment, got %s %v", r.Status, err)
	}
	for i := range 2 {
		if x, ok := r.Integers.Value(i); !ok || x.Cmp(big.NewInt(1)) != 0 {
			t.Fatalf("shipment quantity %d = %v", i, x)
		}
	}
	if manual, ok := r.Boolean.Value(6); !ok || !manual {
		t.Fatal("special handling must be enabled")
	}
	f.Boolean.Clauses = append(f.Boolean.Clauses, []solver.Literal{-6})
	if r, err := lia.Find(context.Background(), f); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("forced impossible shipment: got %s %v", r.Status, err)
	}
}

func TestInvalidAtomIsUnknownEvenWhenCNFHasEmptyClause(t *testing.T) {
	f := lia.Formula{Integers: 2, Boolean: solver.CNF{Variables: 1, Clauses: [][]solver.Literal{{}}}, Atoms: []lia.Atom{{Variable: 1, Constraint: le(2, 1)}}}
	if r, err := lia.Find(context.Background(), f); err == nil || r.Status != solver.Unknown {
		t.Fatalf("invalid theory input must not return proof, got %s %v", r.Status, err)
	}
}
