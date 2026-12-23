package logic_test

import (
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func TestMulHasOneFormPerPolynomial(t *testing.T) {
	b := logic.NewBuilder()
	z := logic.IntSort()
	x, y, w := b.Const("x", z), b.Const("y", z), b.Const("w", z)
	one := b.Int(1)
	for name, pair := range map[string][2]*logic.Term{
		"commutes":    {b.Mul(x, y), b.Mul(y, x)},
		"associates":  {b.Mul(x, b.Mul(y, w)), b.Mul(b.Mul(w, x), y)},
		"distributes": {b.Mul(b.Add(x, one), y), b.Add(b.Mul(x, y), y)},
		"square":      {b.Mul(b.Add(x, y), b.Sub(x, y)), b.Sub(b.Mul(x, x), b.Mul(y, y))},
		"by a number": {b.Mul(b.Int(3), x), b.Scale(big.NewRat(3, 1), x)},
		"by zero":     {b.Mul(b.Int(0), x), b.Int(0)},
		"embedding":   {b.Mul(b.ToRat(x), b.ToRat(b.Add(y, one))), b.ToRat(b.Mul(x, b.Add(y, one)))},
	} {
		if pair[0] != pair[1] {
			t.Errorf("%s: %s and %s", name, pair[0], pair[1])
		}
	}
	p := b.Const("p", logic.RatSort())
	if l, r := b.Mul(p, b.ToRat(b.Mul(x, y))), b.Mul(b.Mul(b.ToRat(y), p), b.ToRat(x)); l != r {
		t.Errorf("mixed factors: %s and %s", l, r)
	}
	v := b.Var("v", z)
	if got := b.Replace(b.Mul(v, y), map[*logic.Term]*logic.Term{v: b.Int(2)}); got != b.Add(y, y) {
		t.Errorf("replacing a factor gave %s", got)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
	if b.Mul(x, p); b.Err() == nil {
		t.Error("a product of an Int and a Rat was accepted")
	}
}

func TestDivisionIsGo(t *testing.T) {
	b := logic.NewBuilder()
	z := logic.IntSort()
	x, y := b.Const("x", z), b.Const("y", z)
	for l := int64(-7); l <= 7; l++ {
		for r := int64(-4); r <= 4; r++ {
			m := logic.NewModel()
			m.Consts["x"], m.Consts["y"] = number(t, l), number(t, r)
			q, err := m.Eval(b.TruncDiv(x, y))
			if err != nil {
				t.Fatal(err)
			}
			s, err := m.Eval(b.TruncMod(x, y))
			if err != nil {
				t.Fatal(err)
			}
			if r == 0 {
				continue // unspecified, but it has a value
			}
			if q.Key() != number(t, l/r).Key() || s.Key() != number(t, l%r).Key() {
				t.Errorf("%d and %d: / is %s, %% is %s", l, r, q, s)
			}
			if b.TruncDiv(b.Int(l), b.Int(r)) != b.Int(l/r) || b.TruncMod(b.Int(l), b.Int(r)) != b.Int(l%r) {
				t.Errorf("numerals %d and %d are folded wrongly", l, r)
			}
		}
	}
	if b.Owns(b.TruncDiv(x, b.Int(0))) == false || b.Err() != nil {
		t.Error("division by the numeral zero must be a term")
	}
}

func TestAbstractReachesEverythingAndRefusesCapture(t *testing.T) {
	b := logic.NewBuilder()
	z := logic.IntSort()
	c, x := b.Const("c", z), b.Const("x", z)
	v, w := b.Var("v", z), b.Var("w", z)
	f := b.Func("f", []*logic.Sort{z, z}, z)
	body := func(c *logic.Term) *logic.Term {
		return b.Forall([]*logic.Term{w}, [][]*logic.Term{{b.Apply(f, c, w)}}, b.Le(b.Apply(f, c, w), b.Add(c, x)))
	}
	if got := b.Abstract(body(c), map[*logic.Term]*logic.Term{c: v}); got != body(v) {
		t.Errorf("got %s, want %s", got, body(v))
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
	if b.Abstract(body(c), map[*logic.Term]*logic.Term{c: w}); b.Err() == nil {
		t.Error("w was captured")
	}
}

func TestSimplifiedPatternsAreDropped(t *testing.T) {
	b := logic.NewBuilder()
	z := logic.IntSort()
	o, v := b.Const("o", logic.OptionOf(z)), b.Var("v", z)
	f := b.Func("f", []*logic.Sort{z}, z)
	q := b.Forall([]*logic.Term{v}, [][]*logic.Term{{b.Get(o), b.Apply(f, v)}}, b.Le(b.Get(o), b.Apply(f, v)))
	got := b.Abstract(q, map[*logic.Term]*logic.Term{o: b.Some(b.Int(3))}) // Get(Some(3)) is 3, no pattern
	want := b.Forall([]*logic.Term{v}, [][]*logic.Term{{b.Apply(f, v)}}, b.Le(b.Int(3), b.Apply(f, v)))
	if b.Err() != nil || got != want {
		t.Errorf("got %s (%v), want %s", got, b.Err(), want)
	}
}
