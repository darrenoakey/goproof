package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver/logic"
)

// A condition over terms, or one in no form or in both, is neither a proof nor a
// counterexample.
func TestTermObligationsAreUndecided(t *testing.T) {
	b := logic.NewBuilder()
	terms := &front.TermQuery{Builder: b, Prove: b.False()}
	linear := front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: 1}}} // true
	for _, c := range []struct {
		name  string
		loops front.LoopVerification
		want  string // the start of the reason
	}{
		{"entry over terms", front.LoopVerification{EntryTerms: terms}, "loop function requires: it needs"},
		{"no entry", front.LoopVerification{}, "loop function requires: it is not stated"},
		{"two entries", front.LoopVerification{Entry: linear, EntryTerms: terms}, "loop function requires: it is not stated"},
		{"obligation over terms", front.LoopVerification{Entry: linear, Obligations: []front.Obligation{{Reason: "assertion", Terms: terms}}}, "assertion: it needs"},
		{"empty obligation", front.LoopVerification{Entry: linear, Obligations: []front.Obligation{{Reason: "assertion"}}}, "assertion: it is not stated"},
		{"obligation in two forms", front.LoopVerification{Entry: linear, Obligations: []front.Obligation{{Reason: "assertion", Proof: linear, Terms: terms}}}, "assertion: it is not stated"},
	} {
		p := nativegobra.NewProver([]front.Function{{Name: "f", Mathematical: true, Loops: &c.loops}})
		if out := p.Prove(context.Background(), "f"); out.Status != "unknown" || !strings.HasPrefix(out.Reason, c.want) {
			t.Errorf("%s: got %s, %q; want unknown, %q", c.name, out.Status, out.Reason, c.want)
		}
	}
}
