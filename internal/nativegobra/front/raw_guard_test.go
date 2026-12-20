package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawCheckedWideGuardAndIntermediateOverflow(t *testing.T) {
	for _, test := range []struct{ name, bound, want, detail string }{
		{"intermediate overflow", "x <= 250", "counterexample", "integer overflow: mul"},
		{"guarded multiplication", "x < 11 && 250 >= x", "proved", "verification condition(s)"},
		{"unsatisfiable wide guard", "250 < x", "unknown", "no satisfying input"},
	} {
		t.Run(test.name, func(t *testing.T) {
			// Scalar portions of subexpression_overflow.gobra. The real
			// original also includes pointer and array operations, still refused.
			src := []byte("package inventory\n/* comment with an apparent function: func Ignored() {} */\nrequires 0 < x && (" + test.bound + ")\nfunc Check(x int8) int8 {\n  return (x*x) / (x+1)\n}\n")
			p, err := front.LoadGobraSnapshot("inventory.gobra", src, front.RawOptions{Overflow: true})
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("lower: %+v %v", p, err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != test.want || !strings.Contains(r.Reason, test.detail) {
				t.Fatalf("want %s (%s): %+v", test.want, test.detail, r)
			}
			if test.want == "counterexample" && (r.Position.Line != 5 || len(r.Parameters) != 1) {
				t.Fatalf("intermediate overflow lost its original location/argument: %+v", r)
			}
		})
	}
}

func TestRawBlockCommentDoesNotAllowDirectives(t *testing.T) {
	for _, comment := range []string{"/*line wrong.gobra:101*/", "/*@ assume false @*/", "/* @ requires false @*/"} {
		p, err := front.LoadGobraFile("inventory.gobra", []byte("package inventory\n"+comment+"\nfunc Check() { assert true }\n"))
		if p != nil || err == nil || !strings.Contains(err.Error(), "inventory.gobra:2:1: native front: unsupported comment or directive") {
			t.Fatalf("want block directive refusal at real source line: %+v %v", p, err)
		}
	}
}
