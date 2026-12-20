// Package nativegobra connects the experimental Go frontend to the native solvers.
package nativegobra

import (
	"context"
	"fmt"
	"go/token"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/bv"
)

// Outcome is a verdict for one function. Counterexample reports the parameter
// values for a falsified precondition-guarded obligation (not a test replay).
type Outcome struct {
	Status        string
	Reason        string
	Position      token.Position
	Parameters    []Parameter
	AbstractModel []Parameter
}

// Parameter is an input assignment in the source type's interpretation.
type Parameter struct{ Name, Value string }

// Prove checks every goal under the requires assumptions. An inconsistent
// precondition gets a visible non-proof instead of a vacuous success.
func Prove(ctx context.Context, f front.Function) Outcome {
	unknown := func(err error, pos token.Position) Outcome {
		return Outcome{Status: "unknown", Reason: err.Error(), Position: pos}
	}
	if len(f.Goals) == 0 {
		return unknown(fmt.Errorf("no verification conditions"), f.Position)
	}
	if exactTerms(f.Assumptions) {
		return proveLinear(ctx, f, unknown(fmt.Errorf("unbounded arithmetic in requires"), f.Position))
	}
	x := make(map[*front.Expr]*bv.Expr)
	inputs := make([]*bv.Expr, len(f.Inputs))
	for i, input := range f.Inputs {
		inputs[i] = convert(x, input)
	}
	constraints := make([]*bv.Expr, len(f.Assumptions), len(f.Assumptions)+1)
	for i, a := range f.Assumptions {
		constraints[i] = convert(x, a)
	}
	r, err := bv.Find(ctx, inputs, constraints)
	if err != nil {
		return unknown(err, f.Position)
	}
	if r.Status != solver.SAT {
		return unknown(fmt.Errorf("requires clauses have no satisfying input"), f.Position)
	}
	for _, g := range f.Goals {
		violation := &bv.Expr{Op: "not", Args: []*bv.Expr{convert(x, g.Condition)}}
		r, err := bv.Find(ctx, inputs, append(constraints, violation))
		if err != nil {
			return unknown(err, g.Position)
		}
		switch r.Status {
		case solver.UNSAT:
		case solver.SAT:
			if err := replay(f, g, r.Values); err != nil {
				return unknown(fmt.Errorf("model replay: %w", err), g.Position)
			}
			if g.ModelBoundary {
				return proveLinear(ctx, f, unknown(fmt.Errorf("%s", g.Reason), g.Position))
			}
			// The model may be an unreachable loop-head state admitted by
			// the invariant cut; it is not a source-level counterexample.
			if g.Abstract {
				return unknown(fmt.Errorf("%s: not proved from the loop invariants", g.Reason), g.Position)
			}
			result := Outcome{Status: "counterexample", Reason: g.Reason, Position: g.Position}
			if f.Heap != nil {
				witness, err := heapWitness(f.Heap, r.Values)
				if err != nil {
					return unknown(err, g.Position)
				}
				result.AbstractModel = witness
				return result
			}
			for _, param := range inputs {
				if strings.Contains(param.Name, "#") {
					continue // a loop-head value, not a source parameter
				}
				result.Parameters = append(result.Parameters, Parameter{Name: param.Name, Value: format(param, r.Values[param.Name])})
			}
			return result
		default:
			return unknown(fmt.Errorf("no solver decision"), g.Position)
		}
	}
	return Outcome{Status: "proved", Reason: fmt.Sprintf("%d verification condition(s)", len(f.Goals)), Position: f.Position}
}

func convert(m map[*front.Expr]*bv.Expr, e *front.Expr) *bv.Expr {
	if v := m[e]; v != nil {
		return v
	}
	v := &bv.Expr{Op: e.Op, Width: e.Width, Signed: e.Signed, Bits: e.Bits, Name: e.Name}
	m[e] = v
	for _, arg := range e.Args {
		v.Args = append(v.Args, convert(m, arg))
	}
	return v
}

func format(e *bv.Expr, raw uint64) string {
	switch {
	case e.Width == 0:
		return strconv.FormatBool(raw != 0)
	case e.Signed:
		return strconv.FormatInt(int64(raw<<(64-e.Width))>>(64-e.Width), 10)
	default:
		return strconv.FormatUint(raw, 10)
	}
}
