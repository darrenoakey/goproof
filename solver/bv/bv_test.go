package bv_test

import (
	"context"
	"fmt"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/bv"
)

func term(op string, args ...*bv.Expr) *bv.Expr { return &bv.Expr{Op: op, Args: args} }

func operation(op string, a *bv.Expr, args ...*bv.Expr) *bv.Expr {
	return &bv.Expr{Op: op, Width: a.Width, Signed: a.Signed, Args: append([]*bv.Expr{a}, args...)}
}

func constant(w int, signed bool, bits uint64) *bv.Expr {
	return &bv.Expr{Op: "const", Width: w, Signed: signed, Bits: bits}
}

func assert(want bool, e *bv.Expr) *bv.Expr {
	if want {
		return e
	}
	return term("not", e)
}

func TestExhaustiveThreeBitArithmetic(t *testing.T) {
	const w = 3
	const limit = 1 << w
	for _, signed := range []bool{false, true} {
		x := &bv.Expr{Op: "var", Width: w, Signed: signed, Name: "x"}
		y := &bv.Expr{Op: "var", Width: w, Signed: signed, Name: "y"}
		lo, hi := 0, limit-1
		if signed {
			lo, hi = -limit/2, limit/2-1
		}
		inRange := func(n int) bool { return lo <= n && n <= hi }
		c := func(n int) *bv.Expr { return constant(w, signed, uint64(n&(limit-1))) }
		for a := lo; a <= hi; a++ {
			for b := lo; b <= hi; b++ {
				var properties []*bv.Expr
				for _, arith := range []struct {
					name string
					math int
					args []*bv.Expr
				}{
					{"add", a + b, []*bv.Expr{y}}, {"sub", a - b, []*bv.Expr{y}},
					{"mul", a * b, []*bv.Expr{y}}, {"mul", a * b, []*bv.Expr{c(b)}}, {"neg", -a, nil},
				} {
					properties = append(properties,
						term("eq", operation(arith.name, x, arith.args...), c(arith.math)),
						assert(inRange(arith.math), term(arith.name+"fits", append([]*bv.Expr{x}, arith.args...)...)),
					)
				}
				properties = append(properties,
					assert(a < b, term("lt", x, y)), assert(a <= b, term("le", x, y)),
					assert(a > b, term("gt", x, y)), assert(a >= b, term("ge", x, y)),
					assert(a == b, term("eq", x, y)), assert(a != b, term("ne", x, y)),
				)
				pin := []*bv.Expr{term("eq", x, c(a)), term("eq", y, c(b))}
				good := append(append([]*bv.Expr{}, pin...), properties...)
				vars := []*bv.Expr{x, y}
				if r, err := bv.Find(context.Background(), vars, good); err != nil || r.Status != solver.SAT {
					t.Fatalf("expected math model x=%d y=%d signed=%v: %+v %v", a, b, signed, r, err)
				}
				all := constant(0, false, 1)
				for _, p := range properties {
					all = term("and", all, p)
				}
				if r, err := bv.Find(context.Background(), vars, append(pin, term("not", all))); err != nil || r.Status != solver.UNSAT {
					t.Fatalf("admitted wrong math x=%d y=%d signed=%v: %+v %v", a, b, signed, r, err)
				}
			}
		}
	}
}

func TestConversionBoundaries(t *testing.T) {
	for _, x := range []struct {
		in, out  *bv.Expr
		expected uint64
		fits     bool
	}{
		{constant(8, true, 255), constant(64, false, 0), ^uint64(0), false},
		{constant(8, true, 255), constant(64, true, 0), ^uint64(0), true},
		{constant(64, false, ^uint64(0)), constant(64, true, 0), ^uint64(0), false},
		{constant(64, true, 1<<63), constant(8, true, 0), 0, false},
		{constant(8, false, 255), constant(16, true, 0), 255, true},
		{constant(8, true, 128), constant(1, true, 0), 0, false},
	} {
		converted := &bv.Expr{Op: "conv", Width: x.out.Width, Signed: x.out.Signed, Args: []*bv.Expr{x.in}}
		value := term("eq", converted, constant(x.out.Width, x.out.Signed, x.expected))
		fits := assert(x.fits, term("convfits", x.in, x.out))
		if r, err := bv.Find(context.Background(), nil, []*bv.Expr{term("not", term("and", fits, value))}); err != nil || r.Status != solver.UNSAT {
			t.Fatalf("conversion %+v to %+v: want matching values; got %+v %v", x.in, x.out, r, err)
		}
	}
}

func TestMalformedAndCyclicExpressionsAreUnknown(t *testing.T) {
	cycle := term("not")
	cycle.Args = []*bv.Expr{cycle}
	v := &bv.Expr{Op: "var", Name: "undeclared"}
	for i, x := range []*bv.Expr{nil, cycle, v, term("not", constant(2, true, 3)), term("eq", v, nil), term("xor", v, v)} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			if r, err := bv.Find(context.Background(), nil, []*bv.Expr{x}); err == nil || r.Status != solver.Unknown {
				t.Fatalf("invalid term %d: got %+v, %v", i, r, err)
			}
		})
	}
}

func TestSeesRawModel(t *testing.T) {
	v := &bv.Expr{Op: "var", Width: 64, Signed: true, Name: "v"}
	u := &bv.Expr{Op: "var", Name: "unused"}
	r, err := bv.Find(context.Background(), []*bv.Expr{v, u}, []*bv.Expr{term("eq", v, constant(64, true, 1<<63))})
	if err != nil || r.Status != solver.SAT || len(r.Values) != 2 || r.Values["v"] != 1<<63 || r.Values["unused"] != 0 {
		t.Fatalf("expected two bindings: %+v %v", r, err)
	}
}
