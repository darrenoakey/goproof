package nativegobra

import (
	"context"
	"fmt"

	"github.com/darrenoakey/goproof/internal/guard"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// loopStateModel marks a counterexample that starts from an arbitrary state the
// invariants allow. It refutes the obligation Gobra checks, not an execution.
const loopStateModel = "gobra-loop-state"

// termsUndecided is the answer to every query over terms until solver/smt, which
// is to decide them, has source.
const termsUndecided = "it needs a theory that is not available yet"

const notOneQuery = "it is not stated in exactly one form"

// noOneQuery reports that a condition has neither form or both. A linear query
// always states at least the negated goal, so an empty one says nothing.
func noOneQuery(q front.Query, terms *front.TermQuery) bool {
	return (len(q.Assumptions) != 0) == (terms != nil)
}

// proveLoops checks the points of a function in order and stops at the first
// that is not proved. Every query is exact, so each answer decides its point.
func proveLoops(ctx context.Context, f front.Function) Outcome {
	if noOneQuery(f.Loops.Entry, f.Loops.EntryTerms) {
		return Outcome{Status: "unknown", Position: f.Position, Reason: "loop function requires: " + notOneQuery}
	}
	if f.Loops.EntryTerms != nil {
		return Outcome{Status: "unknown", Position: f.Position, Reason: "loop function requires: " + termsUndecided}
	}
	status, _, err := decideQuery(ctx, f.Loops.Entry)
	if err != nil || solverOutcome(status) != guard.Refuted { // no state was found
		return Outcome{Status: "unknown", Position: f.Position, Reason: "loop function requires: no satisfying input was found"}
	}
	for _, o := range f.Loops.Obligations {
		if noOneQuery(o.Proof, o.Terms) {
			return Outcome{Status: "unknown", Position: o.Position, Reason: o.Reason + ": " + notOneQuery}
		}
		if o.Terms != nil {
			return Outcome{Status: "unknown", Position: o.Position, Reason: o.Reason + ": " + termsUndecided}
		}
		status, model, err := decideQuery(ctx, o.Proof)
		outcome := solverOutcome(status)
		switch {
		case err != nil:
			return Outcome{Status: "unknown", Position: o.Position, Reason: o.Reason + ": " + err.Error()}
		case guard.GoalDecision(outcome):
			continue
		case outcome != guard.Refuted:
			return Outcome{Status: "unknown", Position: o.Position, Reason: o.Reason + ": no solver decision"}
		}
		out := Outcome{Status: "counterexample", Position: o.Position, Reason: o.Reason, AbstractModel: model, AbstractModelKind: "mathematical"}
		if o.Abstract {
			out.Status, out.AbstractModelKind = "abstract-counterexample", loopStateModel
		}
		return out
	}
	return Outcome{Status: "proved", Position: f.Position, Reason: fmt.Sprintf("%d exact linear condition(s) on the paths through its loops", len(f.Loops.Obligations))}
}
