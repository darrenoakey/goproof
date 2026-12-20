package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawCheckedCompoundAndReturn(t *testing.T) {
	// Ordinary mutations of the checked scalar arithmetic/return shapes in
	// overflow_int32.gobra, not replacements for the pinned original.
	for _, tc := range []struct{ name, code, verdict, detail, value string }{
		{"guarded addition and multi-return", "requires x < 126\nensures a == x+1 && b == x+2\nfunc Check(x int8) (a,b int8) { a = x; a += 1; return a, a+1 }", "proved", "verification condition(s)", ""},
		{"failed addition", "requires x == 127\nfunc Check(x int8) (int8, int8) { x += 1; return x, 0 }", "counterexample", "integer overflow: add", "127"},
		{"failed subtraction", "requires x == -128\nfunc Check(x int8) int8 { x -= 1; return x }", "counterexample", "integer overflow: sub", "-128"},
		{"failed multiplication", "requires x == 64\nfunc Check(x int8) int8 { x *= 2; return x }", "counterexample", "integer overflow: mul", "64"},
		{"return operand overflow", "requires x == 126\nfunc Check(x int8) (int8,int8) { return x+1, x+2 }", "counterexample", "integer overflow: add", "126"},
		{"signed quotient overflow", "requires x == -128\nfunc Check(x int8) int8 { x /= -1; return x }", "counterexample", "integer overflow: div", "-128"},
		{"zero remainder divisor", "requires x == 0\nfunc Check(x int8) int8 { y := int8(1); y %= x; return y }", "counterexample", "division by zero", "0"},
		{"checked signed remainder", "requires x == -7\nensures a == -1\nfunc Check(x int8) (a int8) { a=x; a %= 3; return }", "proved", "verification condition(s)", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code := []byte("package inventory\n" + tc.code + "\n")
			p, err := front.LoadGobraSnapshot("inventory.gobra", code, front.RawOptions{Overflow: true, Int32: true})
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("lower: %+v %v", p, err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != tc.verdict || !strings.Contains(r.Reason, tc.detail) || r.Position.Filename != "inventory.gobra" {
				t.Fatalf("want %s (%s): %+v", tc.verdict, tc.detail, r)
			}
			if tc.value != "" && (len(r.Parameters) != 1 || r.Parameters[0].Value != tc.value || r.Position.Line != 3) {
				t.Fatalf("missing actual argument witness or source site: %+v", r)
			}
		})
	}
}
