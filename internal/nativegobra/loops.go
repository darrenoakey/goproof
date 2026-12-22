package nativegobra

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"

	"github.com/darrenoakey/goproof/internal/guard"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// loopStateModel marks a counterexample that starts from an arbitrary state the
// invariants allow. It refutes the obligation Gobra checks, not an execution.
const loopStateModel = "gobra-loop-state"

// decideTerms is decideQuery for a condition over terms: UNSAT if Prove follows
// from Assume, SAT with a model if it does not, and an error if that is not known.
func decideTerms(ctx context.Context, q *front.TermQuery) (solver.Status, []Parameter, error) {
	a := smt.Check(ctx, q.Builder, smt.Query{Assume: q.Assume, Prove: q.Prove}, smt.DefaultLimits())
	switch a.Verdict {
	case smt.Holds:
		return solver.UNSAT, nil, nil
	case smt.Counterexample:
		if err := logic.Replay(q.Assume, q.Prove, a.Model); err != nil {
			return solver.Unknown, nil, fmt.Errorf("the counterexample does not replay: %w", err)
		}
		var model []Parameter
		for _, name := range slices.Sorted(maps.Keys(a.Model.Consts)) {
			model = append(model, Parameter{Name: name, Value: a.Model.Consts[name].String()})
		}
		return solver.SAT, model, nil
	}
	return solver.Unknown, nil, fmt.Errorf("no solver decision (%s): %s", a.Cause, a.Reason)
}

// decideCondition decides a condition in whichever of the two forms it has.
func decideCondition(ctx context.Context, q front.Query, terms *front.TermQuery) (solver.Status, []Parameter, error) {
	switch {
	case noOneQuery(q, terms):
		return solver.Unknown, nil, errors.New(notOneQuery)
	case terms != nil:
		return decideTerms(ctx, terms)
	}
	return decideQuery(ctx, q)
}

const notOneQuery = "it is not stated in exactly one form"

// noOneQuery reports that a condition has neither form or both. A linear query
// always states at least the negated goal, so an empty one says nothing.
func noOneQuery(q front.Query, terms *front.TermQuery) bool {
	return (len(q.Assumptions) != 0) == (terms != nil)
}

// proveLoops checks the points of a function in order and stops at the first
// that is not proved. Every query is exact, so each answer decides its point.
func proveLoops(ctx context.Context, f front.Function) Outcome {
	// The entry asks whether falsehood follows from requires: only a model shows
	// that it does not. UNSAT here means that requires contradicts itself.
	status, _, err := decideCondition(ctx, f.Loops.Entry, f.Loops.EntryTerms)
	if err != nil || solverOutcome(status) != guard.Refuted { // no state was found
		return Outcome{Status: "unknown", Position: f.Position, Reason: "loop function requires: no satisfying input was found"}
	}
	for _, o := range f.Loops.Obligations {
		status, model, err := decideCondition(ctx, o.Proof, o.Terms)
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
