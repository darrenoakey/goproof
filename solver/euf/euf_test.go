package euf_test

import (
	"context"
	"errors"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
)

func inventory() euf.Formula {
	// Uninterpreted warehouse aliases, aisles, and location labels. The
	// same warehouse must map to the same aisle and location label.
	return euf.Formula{
		Sorts:   3,
		Symbols: []euf.Signature{{Output: 0}, {Output: 0}, {Inputs: []int{0}, Output: 1}, {Inputs: []int{1}, Output: 2}},
		Terms: []euf.Application{
			{Symbol: 0}, {Symbol: 1},
			{Symbol: 2, Args: []euf.Term{0}}, {Symbol: 2, Args: []euf.Term{1}},
			{Symbol: 3, Args: []euf.Term{2}}, {Symbol: 3, Args: []euf.Term{3}},
		},
		Atoms:   []euf.Atom{{Variable: 1, Left: 0, Right: 1}, {Variable: 2, Left: 4, Right: 5}},
		Boolean: solver.CNF{Variables: 3},
	}
}

func TestCongruenceAcrossUninterpretedSorts(t *testing.T) {
	f := inventory()
	f.Boolean.Clauses = [][]solver.Literal{{1}, {-2}}
	if r, err := euf.Find(context.Background(), f); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("expected conflicting location labels, got %s %v", r.Status, err)
	}
	// Different warehouses may still use the same location label. A total
	// model should not invent an injectivity rule for the location function.
	f.Boolean.Clauses = [][]solver.Literal{{-1}, {2}}
	r, err := euf.Find(context.Background(), f)
	if err != nil || r.Status != solver.SAT {
		t.Fatalf("different warehouse aliases may converge, got %s %v", r.Status, err)
	}
	a, _ := r.Model.Value(0)
	b, _ := r.Model.Value(1)
	u, _ := r.Model.Value(4)
	v, _ := r.Model.Value(5)
	if a == b || u != v || u.Sort != 2 {
		t.Fatalf("invalid model: %v %v %v %v", a, b, u, v)
	}
	if z, ok := r.Model.Apply(3, euf.Element{Sort: 1}); !ok || z.Sort != 2 {
		t.Fatalf("model should be total for unrepresented aisle: %v %v", z, ok)
	}
	if _, ok := r.Model.Apply(3, a); ok {
		t.Fatal("application accepted a warehouse where an aisle is required")
	}
}

func TestBooleanRefinementCanPickManualRouting(t *testing.T) {
	f := inventory()
	f.Boolean.Clauses = [][]solver.Literal{{1}, {-2, 3}, {-2}, {2, 3}}
	// A compatible Boolean theory needs non-conflicting location labels;
	// requiring them distinct via -2 makes this version UNSAT.
	if r, err := euf.Find(context.Background(), f); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("got %s %v", r.Status, err)
	}
	f.Boolean.Clauses = [][]solver.Literal{{1}, {-2, 3}}
	r, err := euf.Find(context.Background(), f)
	if err != nil || r.Status != solver.SAT {
		t.Fatalf("got %s %v", r.Status, err)
	}
	if manual, ok := r.Boolean.Value(3); !ok || !manual {
		t.Fatalf("manual route must be chosen: %v %v", manual, ok)
	}
}

func TestRejectsMalformedOrCanceled(t *testing.T) {
	f := inventory()
	f.Terms[2].Args = []euf.Term{2}
	f.Boolean.Clauses = [][]solver.Literal{{}}
	if r, err := euf.Find(context.Background(), f); err == nil || r.Status != solver.Unknown {
		t.Fatalf("invalid term must not reach UNSAT, got %s %v", r.Status, err)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if r, err := euf.Find(ctx, inventory()); r.Status != solver.Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("want canceled non-decision, got %s %v", r.Status, err)
	}
}
