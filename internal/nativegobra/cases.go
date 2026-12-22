package nativegobra

import (
	"context"
	"fmt"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// proveCases checks an exhaustive case split, one obligation and one case at a
// time so that each solver query stays small. Some case must have a possible
// entry, or the function is unknown and not vacuously proved. The outcome is
// that of the first obligation, in source order, that is not proved in every
// case; a refutation in any case decides that obligation.
func proveCases(ctx context.Context, f front.Function) Outcome {
	check := func(c front.Case, assumptions []*front.Expr, g front.Goal) Outcome {
		one := f
		one.Cases, one.Assumptions, one.Goals = nil, assumptions, []front.Goal{g}
		return proveLinear(ctx, one, Outcome{Status: "unknown", Position: g.Position, Reason: g.Reason})
	}
	possible := false
	for _, c := range f.Cases {
		if len(c.Goals) == 0 || len(c.Goals) != len(f.Cases[0].Goals) {
			return Outcome{Status: "unknown", Position: f.Position, Reason: "cases do not share their verification conditions"}
		}
		if !possible {
			// proveLinear proves a trivial goal only from satisfiable assumptions.
			yes := front.Goal{Condition: &front.Expr{Op: "const", Bits: 1}, Reason: "entry", Position: f.Position}
			possible = check(c, append(c.Assumptions[:len(c.Assumptions):len(c.Assumptions)], c.Entry), yes).Status == "proved"
		}
	}
	if !possible {
		return Outcome{Status: "unknown", Position: f.Position, Reason: "requires clauses have no satisfying input that was found"}
	}
	for i := range f.Cases[0].Goals {
		var open *Outcome
		for _, c := range f.Cases {
			out := check(c, c.Assumptions, c.Goals[i])
			if out.Status == "counterexample" {
				return out
			}
			if out.Status != "proved" && open == nil {
				open = &out
			}
		}
		if open != nil {
			return *open
		}
	}
	return Outcome{Status: "proved", Position: f.Position, Reason: fmt.Sprintf("%d exact linear permission condition(s) in each of %d pointer aliasing(s)", len(f.Cases[0].Goals), len(f.Cases))}
}
