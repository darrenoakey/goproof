package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver/logic"
)

// Conditions over terms are decided like linear ones. The entry needs a model of
// what it assumes; a contradiction, a malformed term, and a condition in no form
// or in both are never a proof.
func TestTermConditions(t *testing.T) {
	b := logic.NewBuilder()
	x := b.Const("x", logic.IntSort())
	positive, atLeastOne := b.Lt(b.Int(0), x), b.Le(b.Int(1), x)
	query := func(prove *logic.Term, assume ...*logic.Term) *front.TermQuery {
		return &front.TermQuery{Builder: b, Assume: assume, Prove: prove}
	}
	broken := logic.NewBuilder()
	broken.Const("!reserved", logic.IntSort())
	malformed := &front.TermQuery{Builder: broken, Prove: broken.True()}
	possible := query(b.False(), positive)
	linear := front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: 1}}} // true
	point := func(proof front.Query, terms *front.TermQuery) []front.Obligation {
		return []front.Obligation{{Reason: "assertion", Proof: proof, Terms: terms}}
	}
	none := front.Query{}
	for _, c := range []struct {
		name   string
		loops  front.LoopVerification
		status string
		reason string // part of it
	}{
		{"follows", front.LoopVerification{EntryTerms: possible, Obligations: point(none, query(atLeastOne, positive))}, "proved", ""},
		{"false", front.LoopVerification{Entry: linear, Obligations: point(none, query(b.Lt(b.Int(1), x), positive))}, "counterexample", "assertion"},
		{"contradictory entry", front.LoopVerification{EntryTerms: query(b.False(), positive, b.Lt(x, b.Int(0))), Obligations: point(none, query(b.False()))}, "unknown", "no satisfying input"},
		{"malformed entry", front.LoopVerification{EntryTerms: malformed}, "unknown", "no satisfying input"},
		{"malformed obligation", front.LoopVerification{Entry: linear, Obligations: point(none, malformed)}, "unknown", "no solver decision"},
		{"no entry", front.LoopVerification{}, "unknown", "no satisfying input"},
		{"two entries", front.LoopVerification{Entry: linear, EntryTerms: possible}, "unknown", "no satisfying input"},
		{"empty obligation", front.LoopVerification{Entry: linear, Obligations: point(none, nil)}, "unknown", "exactly one form"},
		{"obligation in two forms", front.LoopVerification{Entry: linear, Obligations: point(linear, possible)}, "unknown", "exactly one form"},
	} {
		p := nativegobra.NewProver([]front.Function{{Name: "f", Mathematical: true, Loops: &c.loops}})
		if out := p.Prove(context.Background(), "f"); out.Status != c.status || !strings.Contains(out.Reason, c.reason) {
			t.Errorf("%s: got %s, %q; want %s, %q", c.name, out.Status, out.Reason, c.status, c.reason)
		}
	}
}
