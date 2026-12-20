package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawUncheckedBitwiseGobraContract(t *testing.T) {
	for _, tc := range []struct{ name, code, verdict, detail string }{
		{"total compound", "x := 1; x |= 2", "proved", "2 checked state transition(s), 0 verification condition(s)"},
		{"post-state binding", "x := 1; x |= 2; assert x == (1 | x);", "abstract-counterexample", "assertion"},
		{"same input functions are congruent", "x := 1; y := 1; x |= 2; y |= 2; assert x == y;", "proved", "1 verification condition(s)"},
		{"no fictional width bounds", "x := int8(1); x |= 2; assert x != 127;", "abstract-counterexample", "assertion"},
		{"nonnegative right shift", "x := int16(10); y := 16; x >>= y", "proved", "1 verification condition(s)"},
		{"negative left shift", "x := int16(10); y := -1; x <<= y", "counterexample", "shift count may be negative"},
		{"negative right shift", "x := int16(10); y := -1; x >>= y", "counterexample", "shift count may be negative"},
		{"actually false assertion", "x := int16(1); x &= 2; assert false;", "counterexample", "assertion"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte("package inventory\nfunc Check() { " + tc.code + " }\n")
			p, err := front.LoadGobraFile("inventory.gobra", src)
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("lower: %+v %v", p, err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != tc.verdict || !strings.Contains(r.Reason, tc.detail) || r.Position.Filename != "inventory.gobra" {
				t.Fatalf("want %s (%s): %+v", tc.verdict, tc.detail, r)
			}
			if tc.verdict == "abstract-counterexample" && (r.AbstractModelKind != "gobra-uninterpreted-integer" || len(r.Parameters) != 0) {
				t.Fatalf("a Gobra model witness is not a concrete Go counterexample: %+v", r)
			}
		})
	}
}

func TestRawUncheckedBitwiseUnsupportedRemainsClosed(t *testing.T) {
	for _, tc := range []struct{ code, reason string }{
		{"x := 1; x |= 2; if false { x += 1 }", "unsupported token"},
		{"x := 1; x |= 2; if false { x = 1 }", "straight-line body"},
		{"x := 1; y := 2; x |= y; y <<= x", "requires a known count"},
		{"x := 1; x |= 2; assert x < 3;", "equality or disequality"},
		{"x := 1; x |= 2; assert x + 1 == 0;", "unsupported raw uninterpreted bitwise operand"},
	} {
		p, err := front.LoadGobraFile("inventory.gobra", []byte("package inventory\nfunc Check() { "+tc.code+" }\n"))
		if p != nil || err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("want %q, got %+v, %v", tc.reason, p, err)
		}
	}
}
