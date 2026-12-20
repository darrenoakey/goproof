package idl_test

import (
	"context"
	"errors"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/idl"
)

func require(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func solve(t *testing.T, s *idl.Session, want solver.Status) idl.Model {
	t.Helper()
	r, err := s.Check(context.Background())
	if err != nil || r.Status != want {
		t.Fatalf("Check: got %s %v, want %s", r.Status, err, want)
	}
	return r.Model
}

func TestUnboundedModelAndNoInt64Wrap(t *testing.T) {
	var s idl.Session
	require(t, s.DeclareInt("arrival"))
	require(t, s.DeclareInt("dispatch"))
	large := new(big.Int).Lsh(big.NewInt(1), 200)
	lower := new(big.Int).Neg(large)
	l := idl.Le("", "arrival", lower)
	lower.SetInt64(0) // the constructed constraint still holds -2^200
	require(t, s.Assert(l))
	require(t, s.Assert(idl.Le("arrival", "dispatch", big.NewInt(-30))))
	m := solve(t, &s, solver.SAT)
	a, aok := m.Int("arrival")
	d, dok := m.Int("dispatch")
	if !aok || !dok || a.Cmp(large) < 0 || new(big.Int).Sub(d, a).Cmp(big.NewInt(30)) < 0 {
		t.Fatalf("invalid timeline: %v, %v", a, d)
	}
	a.SetInt64(0)
	a, _ = m.Int("arrival")
	if a.Cmp(large) < 0 {
		t.Fatal("model accessor exposed mutable state")
	}
	if _, present := m.Int(""); present {
		t.Fatal("the zero constant must not be a declared variable")
	}
}

func TestRefinementMayChangeOneDisjunctAndScopesDoNotLeak(t *testing.T) {
	var s idl.Session
	require(t, s.DeclareInt("slot"))
	require(t, s.DeclareBool("manual"))
	tooEarly := idl.Le("slot", "", big.NewInt(1))
	p := idl.Bool("manual")
	require(t, s.Assert(tooEarly.Not()))
	require(t, s.Assert(p, tooEarly))
	m := solve(t, &s, solver.SAT)
	if v, ok := m.Bool("manual"); !ok || !v {
		t.Fatal("only manual is feasible")
	}
	require(t, s.Push())
	require(t, s.DeclareInt("override"))
	require(t, s.Assert(p.Not()))
	m = solve(t, &s, solver.UNSAT)
	if _, ok := m.Bool("manual"); ok {
		t.Fatal("UNSAT supplied a model")
	}
	require(t, s.Pop())
	m = solve(t, &s, solver.SAT)
	if _, ok := m.Int("override"); ok {
		t.Fatal("popped declaration leaked")
	}
	if err := s.Assert(idl.Le("override", "slot", big.NewInt(0))); err == nil {
		t.Fatal("a popped declaration is not in scope")
	}
	if err := s.Pop(); err == nil {
		t.Fatal("Pop unexpectedly accepted an empty stack")
	}
}

func TestThreeEventNegativeCycle(t *testing.T) {
	var s idl.Session
	for _, k := range []string{"open", "service", "close"} {
		require(t, s.DeclareInt(k))
	}
	for _, p := range [][2]string{{"open", "service"}, {"service", "close"}, {"close", "open"}} {
		require(t, s.Assert(idl.Le(p[0], p[1], big.NewInt(-1))))
	}
	solve(t, &s, solver.UNSAT)
}

func TestExactSmallDomainsAgainstEnumeration(t *testing.T) {
	for a := -3; a <= 3; a++ {
		for b := -3; b <= 3; b++ {
			var s idl.Session
			le := func(x, y string, n int) idl.Literal { return idl.Le(x, y, big.NewInt(int64(n))) }
			require(t, s.DeclareInt("x"))
			require(t, s.DeclareInt("y"))
			for _, x := range []string{"x", "y"} {
				require(t, s.Assert(le(x, "", 2)))
				require(t, s.Assert(le("", x, 2)))
			}
			require(t, s.Assert(le("x", "y", a)))
			require(t, s.Assert(le("y", "x", b)))
			require(t, s.Assert(le("x", "", 1).Not(), le("y", "", -1)))
			want := solver.UNSAT
			for x := -2; x <= 2; x++ {
				for y := -2; y <= 2; y++ {
					if x-y <= a && y-x <= b && (x > 1 || y <= -1) {
						want = solver.SAT
					}
				}
			}
			solve(t, &s, want)
		}
	}
}

func TestRejectedChangesAndUnknown(t *testing.T) {
	var s idl.Session
	require(t, s.DeclareInt("x"))
	for _, invalid := range []idl.Literal{idl.Bool("x"), idl.Le("n", "", big.NewInt(0)), idl.Le("x", "", nil)} {
		if err := s.Assert(invalid); err == nil {
			t.Fatal("accepted invalid input")
		}
	}
	huge := new(big.Int).Lsh(big.NewInt(1), 4096)
	if err := s.Assert(idl.Le("x", "", huge)); !errors.Is(err, solver.ErrLimit) {
		t.Fatalf("want limit error, got %v", err)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if r, err := s.Check(ctx); r.Status != solver.Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("want unknown with cancellation, got %s %v", r.Status, err)
	}
	solve(t, &s, solver.SAT) // failures did not add assertions
	require(t, s.Assert())
	solve(t, &s, solver.UNSAT)
}
