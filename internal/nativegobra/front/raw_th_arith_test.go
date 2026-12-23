package front

import (
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func TestProductsAreOnePolynomial(t *testing.T) {
	r := termRun()
	b, c := r.logic(), &feCheck{data: map[string]any{}}
	z := logic.IntSort()
	x, y := sliceAtom("x"), sliceAtom("y")
	tx, ty := b.Const("x", z), b.Const("y", z)
	times := func(p, q sliceInt) sliceInt {
		return r.termInt(thProduct(c, b, thPolynomial(r, p), thPolynomial(r, q)))
	}
	xy := times(x, y)
	if len(xy.t) != 1 || times(y, x).String() != xy.String() {
		t.Errorf("x*y is %s and y*x is %s", xy, times(y, x))
	}
	// (x*y + x) * y, where the product has a name
	if got, want := thPolynomial(r, times(xy.plus(x, 1), y)), b.Add(b.Mul(b.Mul(tx, ty), ty), b.Mul(tx, ty)); got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	// What is no plain definition stays a name.
	q := r.divide(x, 2)
	if got := thPolynomial(r, q); got != r.intTerm(q) {
		t.Errorf("a quotient by a number became %s", got)
	}
	if b.Err() != nil || r.err != nil {
		t.Fatal(b.Err(), r.err)
	}
}

// With --disableNL a product of unknowns has no meaning, and what is linear keeps its.
func TestProductsWithDisableNL(t *testing.T) {
	b, c := logic.NewBuilder(), &feCheck{data: map[string]any{thNoProducts: true}}
	z := logic.IntSort()
	x, y := b.Const("x", z), b.Const("y", z)
	xy := thProduct(c, b, x, y)
	if xy.Op() != logic.OpApp || thProduct(c, b, y, x) != xy {
		t.Errorf("x*y is %s and y*x is %s", xy, thProduct(c, b, y, x))
	}
	if got, want := thProduct(c, b, b.Add(x, b.Int(2)), y), b.Add(xy, y, y); got != want {
		t.Errorf("(x+2)*y is %s, want %s", got, want)
	}
	if got := thProduct(c, b, b.Int(3), y); got != b.Add(y, y, y) {
		t.Errorf("3*y is %s", got)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

// Gobra has no value for a bit operation in code, so nothing may be folded that has one
// in it (S6 of CROSS-solver.md). It needs the front end's 1b76092 as well.
func TestProductsDoNotFoldBitOperations(t *testing.T) {
	for _, e := range []string{"(1 | 2) * 1 == 3", "(1 << 3) / 2 == 4", "7 % (6 & 3) == 1"} {
		lines, p, err := sharedLines("bits.gobra", []byte("package bits\n\nfunc f() {\n\tassert "+e+"\n}\n"))
		if len(lines) != 0 {
			t.Errorf("%s: type errors in lines %v", e, lines)
		}
		if err == nil && (p == nil || len(p.Outside) == 0) {
			t.Errorf("%s: lowered: %+v", e, p)
		}
	}
}

// Every quotient by an unknown demands that the divisor is not zero; one by a number
// demands nothing.
func TestDivisorObligations(t *testing.T) {
	_, p, err := sharedLines("products.gobra", theoryDoc(t, "own", "products.gobra"))
	if err != nil || p == nil {
		t.Fatalf("products.gobra was not lowered: %v", err)
	}
	found := map[string]int{}
	for _, f := range p.Functions {
		if f.Loops == nil {
			continue
		}
		for _, o := range f.Loops.Obligations {
			if id, _ := GobraID(o.Reason); id == "precondition_error" {
				found[f.Name]++
			}
		}
	}
	for name, want := range map[string]bool{"divide": true, "bad_divide": true, "guarded": true, "quantified": true, "bad_quantified": true, "triangle": false, "monotone": false} {
		if (found["products."+name] > 0) != want {
			t.Errorf("%s: %d obligations of a divisor, want some: %t", name, found["products."+name], want)
		}
	}
}
