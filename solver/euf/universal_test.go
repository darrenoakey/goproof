package euf_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
)

func at(symbol int, args ...*euf.Pattern) *euf.Pattern {
	return &euf.Pattern{Variable: -1, Symbol: symbol, Args: args}
}

func TestUniversalRoutingRuleRefutesAnOrdinaryGroundClaim(t *testing.T) {
	// Every aisle routes back to its own label. Refute a claim that a
	// particular aisle routes to a different label.
	f := euf.Formula{
		Sorts:   1,
		Symbols: []euf.Signature{{Output: 0}, {Inputs: []int{0}, Output: 0}},
		Terms:   []euf.Application{{Symbol: 0}, {Symbol: 1, Args: []euf.Term{0}}},
		Atoms:   []euf.Atom{{Variable: 1, Left: 0, Right: 1}},
		Boolean: solver.CNF{Variables: 1, Clauses: [][]solver.Literal{{-1}}},
	}
	x := &euf.Pattern{Variable: 0}
	axiom := euf.Universal{Variables: []int{0}, Clauses: [][]euf.Equation{{{Left: at(1, x), Right: x}}}}
	if r, err := euf.DecideUniversal(context.Background(), f, []euf.Universal{axiom}); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("got %s %v, want UNSAT", r.Status, err)
	}
}

func TestUniversalModelMustCoverUnnamedValues(t *testing.T) {
	f := euf.Formula{
		Sorts:   1,
		Symbols: []euf.Signature{{Output: 0}, {Inputs: []int{0}, Output: 0}},
		Terms:   []euf.Application{{Symbol: 0}},
	}
	x := &euf.Pattern{Variable: 0}
	identity := euf.Universal{Variables: []int{0}, Clauses: [][]euf.Equation{{{Left: at(1, x), Right: x}}}}
	if r, err := euf.DecideUniversal(context.Background(), f, []euf.Universal{identity}); err != nil || r.Status != solver.SAT {
		t.Fatalf("checked model of identity was %s %v", r.Status, err)
	}
	constant := euf.Universal{Variables: []int{0}, Clauses: [][]euf.Equation{{{Left: at(1, x), Right: at(0)}}}}
	// Instance for named x does not constrain the default value of f on
	// the model's unnamed element. Replay must not pass it as SAT.
	r, err := euf.DecideUniversal(context.Background(), f, []euf.Universal{constant})
	if r.Status != solver.Unknown || err == nil || !strings.Contains(err.Error(), "universally quantified axiom") {
		t.Fatalf("missing model assignment must not count as SAT: %s %v", r.Status, err)
	}
}

func TestUniversalWithoutNamedValuesAndInvalidPattern(t *testing.T) {
	f := euf.Formula{Sorts: 1}
	x := &euf.Pattern{Variable: 0}
	law := euf.Universal{Variables: []int{0}, Clauses: [][]euf.Equation{{{Left: x, Right: x, Negative: true}}}}
	if r, err := euf.DecideUniversal(context.Background(), f, []euf.Universal{law}); err != nil || r.Status != solver.UNSAT {
		t.Fatalf("domains are nonempty, got %s %v", r.Status, err)
	}
	x.Variable = 2
	if r, err := euf.DecideUniversal(context.Background(), f, []euf.Universal{law}); err == nil || r.Status != solver.Unknown {
		t.Fatalf("invalid pattern yielded %s %v", r.Status, err)
	}
}
