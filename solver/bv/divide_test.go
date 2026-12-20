package bv_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/bv"
)

func TestExhaustiveDivisionAndRemainder(t *testing.T) {
	const w = 3
	for _, signed := range []bool{false, true} {
		x := &bv.Expr{Op: "var", Width: w, Signed: signed, Name: "x"}
		y := &bv.Expr{Op: "var", Width: w, Signed: signed, Name: "y"}
		lo, hi := 0, (1<<w)-1
		if signed {
			lo, hi = -(1 << (w - 1)), (1<<(w-1))-1
		}
		c := func(n int) *bv.Expr { return constant(w, signed, uint64(n&((1<<w)-1))) }
		for a := lo; a <= hi; a++ {
			for b := lo; b <= hi; b++ {
				q, r := 0, 0
				if b != 0 {
					q, r = a/b, a%b
				}
				expected := term("and", term("eq", operation("div", x, y), c(q)), term("eq", operation("mod", x, y), c(r)))
				expected = term("and", expected, assert(b != 0 && q >= lo && q <= hi, term("divfits", x, y)))
				pin := []*bv.Expr{term("eq", x, c(a)), term("eq", y, c(b))}
				vars := []*bv.Expr{x, y}
				if ans, err := bv.Find(context.Background(), vars, append(pin, expected)); err != nil || ans.Status != solver.SAT {
					t.Fatalf("valid quotient and remainder unavailable at x=%d y=%d signed=%v: %s %v", a, b, signed, ans.Status, err)
				}
				if ans, err := bv.Find(context.Background(), vars, append(pin, term("not", expected))); err != nil || ans.Status != solver.UNSAT {
					t.Fatalf("different value admitted at x=%d y=%d signed=%v: %s %v", a, b, signed, ans.Status, err)
				}
			}
		}
	}
}
