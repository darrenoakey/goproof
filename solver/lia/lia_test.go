package lia_test

import (
	"context"
	"errors"
	"math/big"
	"math/rand"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/lia"
)

func le(bound int64, coefficients ...int64) lia.Inequality {
	r := lia.Inequality{Bound: big.NewInt(bound)}
	for _, c := range coefficients {
		r.Coeff = append(r.Coeff, big.NewInt(c))
	}
	return r
}

func check(t *testing.T, variables int, rows []lia.Inequality, status solver.Status) lia.Model {
	t.Helper()
	r, err := lia.Solve(context.Background(), variables, rows)
	if r.Status != status || err != nil {
		t.Fatalf("got %s, %v; want %s", r.Status, err, status)
	}
	return r.Model
}

func TestLargeInventorySchedule(t *testing.T) {
	// Each box holds two parts, each crate holds three.  Find a shipment
	// of exactly the requested quantity, with strictly positive counts.
	quantity := new(big.Int).Lsh(big.NewInt(1), 180)
	p, m := le(0, 2, 3), le(0, -2, -3)
	p.Bound.Set(quantity)
	m.Bound.Neg(quantity)
	r := check(t, 2, []lia.Inequality{p, m, le(-1, -1, 0), le(-1, 0, -1)}, solver.SAT)
	box, ok := r.Value(0)
	crate, ok2 := r.Value(1)
	if !ok || !ok2 || box.Sign() <= 0 || crate.Sign() <= 0 ||
		new(big.Int).Add(new(big.Int).Mul(box, big.NewInt(2)), new(big.Int).Mul(crate, big.NewInt(3))).Cmp(quantity) != 0 {
		t.Fatalf("unexpected model %v %v", box, crate)
	}
}

func TestFractionalRationalSolutionDoesNotCount(t *testing.T) {
	for _, sign := range []int64{1, -1} {
		// x+y=±1, x-y=0; the midpoint satisfies the rational projection
		// but the two exact integer branches are both infeasible.
		r := check(t, 2, []lia.Inequality{le(sign, 1, 1), le(-sign, -1, -1), le(0, 1, -1), le(0, -1, 1)}, solver.UNSAT)
		if _, present := r.Value(0); present {
			t.Fatal("UNSAT provided a model")
		}
	}
}

func TestGCDAllowsAnIntegerCutOnNegativeBounds(t *testing.T) {
	check(t, 2, []lia.Inequality{le(-3, 2, 4), le(3, -2, -4)}, solver.UNSAT)
	check(t, 2, []lia.Inequality{le(-4, 2, 4), le(4, -2, -4)}, solver.SAT)
}

func TestCompareWithSmallFiniteInventory(t *testing.T) {
	rng := rand.New(rand.NewSource(20261220))
	for i := 0; i < 150; i++ {
		var rows []lia.Inequality
		const variables = 3
		for j := 0; j < variables; j++ {
			c := make([]int64, variables)
			c[j] = 1
			rows = append(rows, le(2, c...))
			c[j] = -1
			rows = append(rows, le(2, c...))
		}
		for j := 0; j < 4; j++ {
			rows = append(rows, le(int64(rng.Intn(11)-5), int64(rng.Intn(7)-3), int64(rng.Intn(7)-3), int64(rng.Intn(7)-3)))
		}
		want := solver.UNSAT
		for x := int64(-2); x <= 2; x++ {
			for y := int64(-2); y <= 2; y++ {
				for z := int64(-2); z <= 2; z++ {
					ok := true
					for _, r := range rows {
						if r.Coeff[0].Int64()*x+r.Coeff[1].Int64()*y+r.Coeff[2].Int64()*z > r.Bound.Int64() {
							ok = false
							break
						}
					}
					if ok {
						want = solver.SAT
					}
				}
			}
		}
		r, err := lia.Solve(context.Background(), variables, rows)
		if err != nil || r.Status != want {
			t.Fatalf("case %d: got %s %v; want %s", i, r.Status, err, want)
		}
	}
}

func TestInvalidAndLimitDoNotMisreportUnsat(t *testing.T) {
	for _, tc := range []struct {
		vars int
		rows []lia.Inequality
	}{
		{-1, nil}, {999, nil}, {2, []lia.Inequality{le(1, 1)}}, {0, []lia.Inequality{{}}},
	} {
		r, err := lia.Solve(context.Background(), tc.vars, tc.rows)
		if r.Status != solver.Unknown || err == nil {
			t.Fatalf("invalid input: got %s %v", r.Status, err)
		}
	}
	check(t, 0, nil, solver.SAT)
	check(t, 0, []lia.Inequality{le(-1)}, solver.UNSAT)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if r, err := lia.Solve(ctx, 0, nil); r.Status != solver.Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled: got %s %v", r.Status, err)
	}
}
