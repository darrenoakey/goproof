package solver_test

import (
	"context"
	"errors"
	"testing"

	"github.com/darrenoakey/goproof/solver"
)

func TestExclusiveSchedulingModes(t *testing.T) {
	f := solver.CNF{Variables: 3, Clauses: [][]solver.Literal{{1, 2}, {-1, -2}, {2}}}
	sat, err := solver.Solve(context.Background(), f)
	if err != nil || sat.Status != solver.SAT {
		t.Fatalf("want SAT; got %s, %v", sat.Status, err)
	}
	for _, want := range []solver.Literal{-1, 2, -3} {
		if value, ok := sat.Model.Value(want); !ok || !value {
			t.Fatalf("model literal %d = %v, %v", want, value, ok)
		}
	}
	if _, ok := sat.Model.Value(0); ok {
		t.Fatal("model supplied a zero literal")
	}
	f.Clauses = append(f.Clauses, []solver.Literal{1})
	unsat, err := solver.Solve(context.Background(), f)
	if err != nil || unsat.Status != solver.UNSAT {
		t.Fatalf("want UNSAT; got %s, %v", unsat.Status, err)
	}
	if _, ok := unsat.Model.Value(1); ok {
		t.Fatal("UNSAT supplied a model")
	}
}

func TestEmptyCNF(t *testing.T) {
	for _, test := range []struct {
		clauses [][]solver.Literal
		status  solver.Status
	}{{nil, solver.SAT}, {[][]solver.Literal{{}}, solver.UNSAT}} {
		r, err := solver.Solve(context.Background(), solver.CNF{Clauses: test.clauses})
		if err != nil || r.Status != test.status {
			t.Fatalf("%v: got %s, %v; want %s", test.clauses, r.Status, err, test.status)
		}
	}
}

func TestUnknownIsNotUnsat(t *testing.T) {
	for _, f := range []solver.CNF{
		{Variables: -1},
		{Variables: 1, Clauses: [][]solver.Literal{{0}}},
		{Variables: 1, Clauses: [][]solver.Literal{{-2147483648}}},
		{Variables: 100001},
	} {
		r, err := solver.Solve(context.Background(), f)
		if err == nil || r.Status != solver.Unknown {
			t.Fatalf("%+v: got %s, %v, want Unknown with error", f, r.Status, err)
		}
		if f.Variables > 100000 && !errors.Is(err, solver.ErrLimit) {
			t.Fatalf("%+v: got %v, want ErrLimit", f, err)
		}
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	r, err := solver.Solve(ctx, solver.CNF{})
	if !errors.Is(err, context.Canceled) || r.Status != solver.Unknown {
		t.Fatalf("canceled: got %s, %v", r.Status, err)
	}
}
