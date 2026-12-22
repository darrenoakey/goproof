package nativegobra_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver/logic"
)

// An obligation over terms leaves its linear query empty. That must be neither
// a proof nor a counterexample.
func TestTermObligationsAreUndecided(t *testing.T) {
	b := logic.NewBuilder()
	terms := &front.TermQuery{Builder: b, Prove: b.False()}
	for name, loops := range map[string]*front.LoopVerification{
		"entry":      {EntryTerms: terms},
		"obligation": {Obligations: []front.Obligation{{Reason: "assertion", Terms: terms}}},
	} {
		p := nativegobra.NewProver([]front.Function{{Name: "f", Mathematical: true, Loops: loops}})
		if out := p.Prove(context.Background(), "f"); out.Status != "unknown" {
			t.Errorf("%s: got %s, want unknown", name, out.Status)
		}
	}
}
