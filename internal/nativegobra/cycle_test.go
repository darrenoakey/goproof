package nativegobra_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The functions of a cycle are proved together or not at all, whichever is asked
// for first and in whatever order.
func TestCallCyclesAreDecidedAsAWhole(t *testing.T) {
	truth := func(v uint64) front.Query {
		return front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: v}}}
	}
	// A point holds if the negation of its goal has no solution.
	holds, fails := truth(0), truth(1)
	fn := func(name string, rule bool, point front.Query, calls ...string) front.Function {
		return front.Function{Name: name, Mathematical: true, CycleRule: rule, Dependencies: calls,
			Loops: &front.LoopVerification{Entry: truth(1), Obligations: []front.Obligation{{Reason: "assertion", Proof: point}}}}
	}
	pure, inline := fn("f", true, holds, "f"), fn("f", true, holds, "f")
	pure.RawPureBoolean, inline.HasInlinePureCalls = true, true
	other := front.Function{Name: "f", Mathematical: true, CycleRule: true, Dependencies: []string{"f"}}
	for _, c := range []struct {
		name      string
		functions []front.Function
		want      map[string]string
	}{
		{"calls itself", []front.Function{fn("f", true, holds, "f")}, map[string]string{"f": "proved"}},
		{"calls itself without the rule", []front.Function{fn("f", false, holds, "f")}, map[string]string{"f": "unknown"}},
		{"calls itself, wrong", []front.Function{fn("f", true, fails, "f")}, map[string]string{"f": "counterexample"}},
		{"two, one wrong", []front.Function{fn("f", true, holds, "g"), fn("g", true, fails, "f")}, map[string]string{"f": "unknown", "g": "counterexample"}},
		{"two, one without the rule", []front.Function{fn("f", true, holds, "g"), fn("g", false, holds, "f")}, map[string]string{"f": "unknown", "g": "unknown"}},
		{"one calls a wrong function outside", []front.Function{fn("f", true, holds, "g"), fn("g", true, holds, "f", "h"), fn("h", true, fails)}, map[string]string{"f": "unknown", "g": "unknown", "h": "counterexample"}},
		{"caller of a cycle", []front.Function{fn("f", true, holds, "g"), fn("g", true, holds, "f"), fn("h", false, holds, "f")}, map[string]string{"f": "proved", "g": "proved", "h": "proved"}},
		{"caller of a wrong cycle", []front.Function{fn("f", true, holds, "g"), fn("g", true, fails, "f"), fn("h", false, holds, "f")}, map[string]string{"f": "unknown", "h": "unknown"}},
		{"pure, calls itself", []front.Function{pure}, map[string]string{"f": "unknown"}},
		{"calls itself in a pure expression", []front.Function{inline}, map[string]string{"f": "unknown"}},
		{"calls itself, not lowered by the executor", []front.Function{other}, map[string]string{"f": "unknown"}},
		{"callee is missing", []front.Function{fn("f", true, holds, "f", "nothing")}, map[string]string{"f": "unknown"}},
	} {
		for first := range c.want {
			p := nativegobra.NewProver(c.functions)
			p.Prove(context.Background(), first)
			for name, want := range c.want {
				if out := p.Prove(context.Background(), name); out.Status != want {
					t.Errorf("%s, %s after %s: got %s (%s), want %s", c.name, name, first, out.Status, out.Reason, want)
				}
			}
		}
	}
}
