package logic_test

import (
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func TestFreshNeverRepeatsAConstant(t *testing.T) {
	// Finding F1: hint "x1" at counter 1 and hint "x" at counter 11 once gave
	// one name, which made two unrelated unknowns equal.
	b := logic.NewBuilder()
	seen := make(map[*logic.Term]string)
	for range 120 {
		for _, hint := range []string{"x1", "x", "x11", "", "1", "1:x", ":", "!1:x"} {
			c := b.Fresh(hint, logic.IntSort())
			if old, ok := seen[c]; ok {
				t.Fatalf("hints %q and %q gave the same constant %s", old, hint, c)
			}
			seen[c] = hint
		}
	}
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
	if first := b.Fresh("y", logic.IntSort()); b.Eq(first, b.Fresh("y", logic.IntSort())) == b.True() {
		t.Fatal("two fresh constants are equal")
	}
	b.Const("!1:x", logic.IntSort())
	if b.Err() == nil {
		t.Fatal("a caller could name a fresh constant")
	}
}

func TestDistinctChecksEveryOperand(t *testing.T) {
	other := logic.NewBuilder().Const("x", logic.IntSort())
	for name, x := range map[string]func(*logic.Builder) *logic.Term{
		"nil":             func(*logic.Builder) *logic.Term { return nil },
		"another builder": func(*logic.Builder) *logic.Term { return other },
		"invalid":         func(b *logic.Builder) *logic.Term { return b.Not(b.Int(1)) },
	} {
		b := logic.NewBuilder()
		if d := b.Distinct(x(b)); b.Err() == nil || b.Owns(d) {
			t.Errorf("%s: accepted as %s", name, d)
		}
	}
	b := logic.NewBuilder()
	if b.Distinct() != b.True() || b.Distinct(b.Int(1)) != b.True() || b.Distinct(b.Int(1), b.Int(1)) != b.False() || b.Err() != nil {
		t.Error("wrong result for valid operands")
	}
}

func TestSecondSignatureIsRefused(t *testing.T) {
	b := logic.NewBuilder()
	in := []*logic.Sort{logic.IntSort()}
	f := b.Func("f", in, logic.IntSort())
	if b.Func("f", in, logic.IntSort()) != f || b.Err() != nil {
		t.Fatal("the same declaration must give the same function")
	}
	g := b.Func("f", in, logic.BoolSort())
	if b.Err() == nil || b.Owns(b.Apply(g, b.Int(1))) {
		t.Fatal("a term was built from the refused declaration")
	}
}

func TestTriggerVariablesAreFree(t *testing.T) {
	b := logic.NewBuilder()
	s := logic.IntSort()
	x, y := b.Var("x", s), b.Var("y", s)
	f := b.Func("f", []*logic.Sort{s, s}, s)
	body := b.Le(b.Int(0), x)
	open := b.Forall([]*logic.Term{x}, [][]*logic.Term{{b.Apply(f, x, y)}}, body)
	if open.Closed() || len(open.Free()) != 1 || open.Free()[0] != y {
		t.Errorf("free variables are %v, not y", open.Free())
	}
	if closed := b.Forall([]*logic.Term{x, y}, [][]*logic.Term{{b.Apply(f, x, y)}}, body); !closed.Closed() {
		t.Errorf("bound variables %v are free", closed.Free())
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

func TestKeyDoesNotDependOnConstructionOrder(t *testing.T) {
	build := func(swap bool) *logic.Term {
		b := logic.NewBuilder()
		s := logic.IntSort()
		if swap {
			b.Const("z", logic.RatSort())
			b.Const("y", s)
		}
		x, y := b.Const("x", s), b.Const("y", s)
		if swap {
			return b.And(b.Lt(y, b.Add(b.Int(3), x)), b.Eq(y, x))
		}
		return b.And(b.Eq(x, y), b.Le(b.Add(y, b.Int(-2)), x))
	}
	p, q := build(false), build(true)
	if p.Key() != q.Key() {
		t.Errorf("%s and %s have different keys", p, q)
	}
	b := logic.NewBuilder()
	if b.Const("x", logic.IntSort()).Key() == b.Var("x", logic.IntSort()).Key() ||
		b.Int(1).Key() == b.Rat(big.NewRat(1, 1)).Key() {
		t.Error("different terms share a key")
	}
}

// Comparisons are normalised by rounding; check them against plain arithmetic.
func TestComparisonsAgreeWithArithmetic(t *testing.T) {
	for a := int64(-3); a <= 3; a++ {
		for k := int64(-4); k <= 4; k++ {
			for _, s := range []*logic.Sort{logic.IntSort(), logic.RatSort()} {
				b := logic.NewBuilder()
				num := func(v int64) *logic.Term {
					if s == logic.IntSort() {
						return b.Int(v)
					}
					return b.Rat(big.NewRat(v, 1))
				}
				x := b.Const("x", s)
				lhs := b.Add(b.Scale(big.NewRat(a, 1), x), num(k))
				le, lt, eq := b.Le(lhs, num(0)), b.Lt(lhs, num(0)), b.Eq(lhs, num(0))
				for v := int64(-5); v <= 5; v++ {
					m := logic.NewModel()
					value, err := logic.NumberValue(s, big.NewRat(v, 1))
					if err != nil {
						t.Fatal(err)
					}
					m.Consts["x"] = value
					sum := a*v + k
					for i, c := range []struct {
						term *logic.Term
						want bool
					}{{le, sum <= 0}, {lt, sum < 0}, {eq, sum == 0}} {
						got, err := m.Eval(c.term)
						if err != nil {
							t.Fatal(err)
						}
						if truth, ok := got.Bool(); !ok || truth != c.want {
							t.Errorf("%s: comparison %d of %d*%d+%d is %t", s, i, a, v, k, truth)
						}
					}
				}
			}
		}
	}
}
