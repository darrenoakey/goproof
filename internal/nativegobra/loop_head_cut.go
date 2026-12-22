package nativegobra

import "github.com/darrenoakey/goproof/internal/nativegobra/front"

// CheckedLoopHeadKind labels a refuted Gobra loop-head obligation of a raw
// checked loop. The pinned OverflowChecksTransform (commit d2c5af5) hoists the
// While condition's bounds check out of the loop and verifies the body for an
// arbitrary head under that condition in unbounded arithmetic. Go wraps the
// condition and leaves the loop before the body runs, so the witness below is
// a replayed loop-head value, never a Go execution or source parameter.
const CheckedLoopHeadKind = "gobra-checked-loop-head"

// loopHeadOutcome reports a refuted Gobra loop-head obligation after its
// model has passed the independent exact replay. The witness names only the
// havocked head inputs the refuted condition mentions, with their replayed
// values; it is never a source parameter set. ok is false when no head value
// can be named, in which case the caller must not claim this provenance.
func loopHeadOutcome(f front.Function, g front.Goal, values map[string]uint64) (Outcome, bool) {
	witness := front.LoopHeadWitness(f, g.Condition)
	if len(witness) == 0 {
		return Outcome{}, false
	}
	out := Outcome{Status: "abstract-counterexample", Reason: g.Reason, Position: g.Position, AbstractModelKind: CheckedLoopHeadKind}
	for _, x := range witness {
		out.AbstractModel = append(out.AbstractModel, Parameter{Name: x.Name, Value: format(x, values[x.Name])})
	}
	return out, true
}
