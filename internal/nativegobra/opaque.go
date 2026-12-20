package nativegobra

import (
	"context"
	"fmt"
	"go/token"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
)

func proveOpaque(ctx context.Context, f front.Function) Outcome {
	v := f.Opaque
	x := v.Formula
	unknown := func(pos token.Position, reason string) Outcome {
		return Outcome{Status: "unknown", Reason: reason, Position: pos}
	}
	// Equality definitions of fresh SSA values are conservative extensions
	// of the integer model. Require a validated execution model even for a
	// body with no assertions, rather than reporting parser/typecheck success.
	r, err := euf.Find(ctx, x)
	if err != nil {
		return unknown(f.Position, err.Error())
	}
	if r.Status != solver.SAT {
		return unknown(f.Position, "no checked uninterpreted transition model")
	}
	for _, goal := range v.Goals {
		x.Boolean.Clauses = append(v.Formula.Boolean.Clauses[:len(v.Formula.Boolean.Clauses):len(v.Formula.Boolean.Clauses)], []solver.Literal{-goal.Literal})
		r, err := euf.Find(ctx, x)
		if err != nil {
			return unknown(goal.Position, err.Error())
		}
		switch r.Status {
		case solver.UNSAT:
		case solver.SAT:
			o := Outcome{Status: "counterexample", Reason: goal.Reason, Position: goal.Position}
			if goal.Abstract {
				o.Status = "abstract-counterexample"
				o.AbstractModelKind = "gobra-uninterpreted-integer"
			}
			return o
		default:
			return unknown(goal.Position, "no equality theory decision")
		}
	}
	return Outcome{Status: "proved", Reason: fmt.Sprintf("%d checked state transition(s), %d verification condition(s)", v.Updates, len(v.Goals)), Position: f.Position}
}
