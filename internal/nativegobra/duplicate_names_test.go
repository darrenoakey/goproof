package nativegobra_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// Two functions of one name are both undecided, and so is their caller: a proof
// of one must not pass for a proof of the other.
func TestFunctionsOfOneNameAreUndecided(t *testing.T) {
	yes := front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: 1}}}
	proved := front.Function{Name: "f", Mathematical: true, Loops: &front.LoopVerification{Entry: yes}}
	caller := front.Function{Name: "g", Mathematical: true, Dependencies: []string{"f"}, Loops: &front.LoopVerification{Entry: yes}}
	if out := nativegobra.NewProver([]front.Function{proved, caller}).Prove(context.Background(), "g"); out.Status != "proved" {
		t.Fatalf("with one f: got %s, %s; want proved", out.Status, out.Reason)
	}
	p := nativegobra.NewProver([]front.Function{proved, proved, caller})
	for _, name := range []string{"f", "g"} {
		if out := p.Prove(context.Background(), name); out.Status == "proved" {
			t.Errorf("%s is proved, though there are two functions f", name)
		}
	}
}
