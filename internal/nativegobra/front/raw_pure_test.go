package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawCheckedPureArithmeticDoesNotSkipOverflow(t *testing.T) {
	for _, test := range []struct{ pre, verdict string }{
		{"requires x < 5\n", "proved"},
		{"", "counterexample"},
	} {
		src := []byte("package ordinary\n" + test.pre + "pure func Add(x int8) int8 { return x + 1 }\n")
		p, err := front.LoadGobraSnapshot("ordinary.gobra", src, front.RawOptions{Overflow: true, Int32: true})
		if err != nil || len(p.Functions) != 1 {
			t.Fatalf("lower: %+v %v", p, err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Add")
		if r.Status != test.verdict || (test.verdict == "counterexample" && (r.Reason != "integer overflow: add" || r.Position.Line != 2 || len(r.Parameters) != 1 || r.Parameters[0].Value != "127")) {
			t.Fatalf("want %s: %+v", test.verdict, r)
		}
	}
}

func TestRawCheckedPureDoesNotAdmitCallsOrAbstractBodies(t *testing.T) {
	for _, test := range []struct{ source, reason string }{
		{"pure func Other(x int8) int8", "abstract pure functions"},
		{"pure func Other(x int8) int8 { x += 1; return x }", "single expression return"},
		{"pure func Other(x int8) int8 { return Add(x) }", "without calls or effects"},
		{"func int16(x int8) int8 { return x+1 }; pure func Other(x int8) int8 { return int16(x) }", "reserved name"},
	} {
		p, err := front.LoadGobraSnapshot("ordinary.gobra", []byte("package ordinary\n"+test.source+"\n"), front.RawOptions{Overflow: true})
		if p != nil || err == nil || !strings.Contains(err.Error(), test.reason) {
			t.Fatalf("want %q: %+v %v", test.reason, p, err)
		}
	}
}
