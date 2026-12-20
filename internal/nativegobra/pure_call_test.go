package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawPureCallsPreserveValueAndDependencyGates(t *testing.T) {
	for _, c := range []struct{ name, def, body, want, why string }{
		{"retained", "requires x\npure func Flag(x bool) bool { return x }", "result := Flag(true); assert result;", "proved", "verification condition"},
		{"discarded", "requires x\npure func Flag(x bool) bool { return !x }", "Flag(true)", "proved", "verification condition"},
		{"discarded total without explicit contract", "pure func Flag(x bool) bool { return !x }", "Flag(true)", "proved", "verification condition"},
		{"discarded negative", "requires x\npure func Flag(x bool) bool { return true }", "Flag(false)", "counterexample", "callee precondition: Flag"},
		{"retained assertion", "requires x\npure func Flag(x bool) bool { return !x }", "r := Flag(true); assert r;", "counterexample", "assertion"},
		{"bad callee postcondition blocks positive", "ensures r\npure func Flag(x bool) (r bool) { return false }", "Flag(true); assert true;", "unknown", "dependency Flag not proved"},
		{"unreachable call stays non-proof for infeasible callee", "requires false\npure func Flag(x bool) bool { return true }", "if false { Flag(true) }; assert true;", "unknown", "dependency Flag not proved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			p, err := front.LoadGobraFile("sample.gobra", []byte("package demo\n"+c.def+"\nfunc Use() { "+c.body+" }\n"))
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Use")
			if r.Status != c.want || !strings.Contains(r.Reason, c.why) {
				t.Fatalf("want %s %s: %+v", c.want, c.why, r)
			}
		})
	}
}
