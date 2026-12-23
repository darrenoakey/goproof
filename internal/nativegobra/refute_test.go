package nativegobra_test

import (
	"context"
	"go/token"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver/logic"
)

// A refute statement succeeds if one of its points fails. It fails if all hold or
// if it has none, and is undecided if that is not known.
func TestRefuteStatements(t *testing.T) {
	truth := func(v uint64) front.Query {
		return front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: v}}}
	}
	holds, fails := front.Obligation{Proof: truth(0)}, front.Obligation{Proof: truth(1)}
	broken := logic.NewBuilder()
	broken.Const("!reserved", logic.IntSort())
	open := front.Obligation{Terms: &front.TermQuery{Builder: broken, Prove: broken.True()}}
	of := func(site int, o front.Obligation) front.Obligation {
		o.Refute = site
		return o
	}
	assertion := fails
	assertion.Reason = "assertion"
	const id = "refute_error:refutation_true_error"
	for _, c := range []struct {
		name   string
		sites  int
		points []front.Obligation
		status string
		id     string
	}{
		{"fails", 1, []front.Obligation{of(1, fails)}, "proved", ""},
		{"fails on one of two paths", 1, []front.Obligation{of(1, holds), of(1, fails)}, "proved", ""},
		{"holds on every path", 1, []front.Obligation{of(1, holds), of(1, holds)}, "counterexample", id},
		{"is never reached", 1, nil, "counterexample", id},
		{"is open", 1, []front.Obligation{of(1, open)}, "unknown", ""},
		{"holds on one path and is open on another", 1, []front.Obligation{of(1, holds), of(1, open)}, "unknown", ""},
		{"fails on one path and is open on another", 1, []front.Obligation{of(1, open), of(1, fails)}, "proved", ""},
		{"the second of two holds", 2, []front.Obligation{of(1, fails), of(2, holds)}, "counterexample", id},
		{"the second of two is never reached", 2, []front.Obligation{of(1, fails)}, "counterexample", id},
		{"is not listed", 0, []front.Obligation{of(1, fails)}, "unknown", ""},
		{"beside a wrong assertion", 1, []front.Obligation{of(1, fails), assertion}, "counterexample", "assert_error:assertion_error"},
	} {
		loops := &front.LoopVerification{Entry: truth(1), Obligations: c.points}
		for i := range c.sites {
			loops.Refutes = append(loops.Refutes, front.RefuteSite{Position: token.Position{Filename: "f.gobra", Line: i + 1}, Reason: "gobra: " + id})
		}
		p := nativegobra.NewProver([]front.Function{{Name: "f", Mathematical: true, Loops: loops}})
		out := p.Prove(context.Background(), "f")
		if got := nativegobra.GobraError(out); out.Status != c.status || got != c.id {
			t.Errorf("%s: got %s, %q (%s); want %s, %q", c.name, out.Status, got, out.Reason, c.status, c.id)
		}
	}
}

// A solution of a query that leaves something out decides nothing: not that the
// entry is possible, not that a point fails, and not that a refute statement
// succeeds. The lack of one is a proof.
func TestPartialQueries(t *testing.T) {
	b := logic.NewBuilder()
	terms := func(prove *logic.Term) *front.TermQuery {
		return &front.TermQuery{Builder: b, Prove: prove, Partial: true}
	}
	truth := front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: 1}}}
	partly := truth
	partly.Partial = true
	site := []front.RefuteSite{{Position: token.Position{Filename: "f.gobra", Line: 1}, Reason: "gobra: refute_error:refutation_true_error"}}
	for _, c := range []struct {
		name   string
		loops  front.LoopVerification
		status string
	}{
		{"point that holds", front.LoopVerification{Entry: truth, Obligations: []front.Obligation{{Terms: terms(b.True())}}}, "proved"},
		{"point with a solution", front.LoopVerification{Entry: truth, Obligations: []front.Obligation{{Terms: terms(b.False())}}}, "unknown"},
		{"linear point with a solution", front.LoopVerification{Entry: truth, Obligations: []front.Obligation{{Proof: partly}}}, "unknown"},
		{"entry", front.LoopVerification{EntryTerms: terms(b.False())}, "unknown"},
		{"refute with a solution", front.LoopVerification{Entry: truth, Refutes: site, Obligations: []front.Obligation{{Refute: 1, Terms: terms(b.False())}}}, "unknown"},
		{"refute that holds", front.LoopVerification{Entry: truth, Refutes: site, Obligations: []front.Obligation{{Refute: 1, Terms: terms(b.True())}}}, "counterexample"},
	} {
		p := nativegobra.NewProver([]front.Function{{Name: "f", Mathematical: true, Loops: &c.loops}})
		if out := p.Prove(context.Background(), "f"); out.Status != c.status {
			t.Errorf("%s: got %s (%s), want %s", c.name, out.Status, out.Reason, c.status)
		}
	}
}
