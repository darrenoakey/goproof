// Package nativegobra connects the experimental Go frontend to the native solvers.
package nativegobra

import (
	"context"
	"fmt"
	"go/token"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/guard"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/bv"
)

// Outcome is a verdict for one function. Parameters are a validated source-term
// model; AbstractModel is not a concrete source input or execution witness.
type Outcome struct {
	Status              string
	Reason              string
	Position            token.Position
	Parameters          []Parameter
	AbstractModel       []Parameter
	AbstractModelKind   string
	Callee              string // Callee whose requires failed, if applicable.
	BlockedBy           string // Immediate dependency preventing proof.
	InfeasiblePureEntry bool   // Solver-established inconsistency, never proof.
	UniversalEntries    []UniversalEntryCheck
	// CallerObligations is structured conditional evidence, set only when
	// every obligation that is the caller's own is discharged while a callee
	// dependency is not. Status stays unknown: this is a conditional proof
	// under the callees' obligations, never an unconditional proof, and it
	// must not satisfy a proof gate by itself. See CallerObligations.Kind
	// for the exact strength that was established.
	CallerObligations *CallerObligations
}

// CallerObligations records a caller's own verification conditions that were
// discharged independently of its callees' bodies.
type CallerObligations struct {
	// Kind is "proved-under-callee-contracts": no goal of this caller
	// contains a callee body term.
	Kind string
	// Discharged counts the caller's own goals that were proved.
	Discharged int
	// Unaided is true when those goals also hold without assuming any callee
	// postcondition. Only then can no callee's false promise be hiding one of
	// this caller's own faults.
	Unaided bool
	// Possible is true when every promise those goals rest on was shown to be
	// one the callee could keep at that call. It serves the same end as Unaided.
	Possible bool
	// Modular is true when a method call was checked against declared
	// clauses only (no callee body in the caller at all).
	Modular bool
	// Callees are the dependency names this evidence is conditional on.
	Callees []string
}

// UniversalEntryCheck records the independent truth check of a closed
// requires clause. Its verdict is not the verdict of the function body.
type UniversalEntryCheck struct {
	Position       token.Position
	Status, Reason string
	Witness        []Parameter
}

// Parameter is an input assignment in the source type's interpretation.
type Parameter struct{ Name, Value string }

// Prove checks a stand-alone function; use NewProver for selected roots with
// modular calls, so their definitions cannot be omitted or implicitly trusted.
func Prove(ctx context.Context, f front.Function) Outcome {
	if len(f.Dependencies) != 0 || len(f.CallResults) != 0 {
		return Outcome{Status: "unknown", Position: f.Position, Reason: "modular calls require proof of local definitions"}
	}
	return proveBody(ctx, f)
}

// solverOutcome maps the solver's real Status to the domain the verdict guard
// is proved over. The decision itself is guard.SolverOutcome, which is
// machine-checked; only these two equality tests are not, because Status is a
// string from another module. TestSolverOutcomeRealStatus pins them.
func solverOutcome(status solver.Status) int {
	return guard.SolverOutcome(status == solver.UNSAT, status == solver.SAT)
}

func proveBody(ctx context.Context, f front.Function) Outcome {
	if len(f.EntryUniversals) > 0 {
		return proveUniversalEntries(ctx, f)
	}
	if f.Opaque != nil {
		return proveOpaque(ctx, f)
	}
	unknown := func(err error, pos token.Position) Outcome {
		return Outcome{Status: "unknown", Reason: err.Error(), Position: pos}
	}
	if f.Slices != nil {
		return proveSlices(ctx, f)
	}
	if f.Loops != nil {
		return proveLoops(ctx, f)
	}
	if len(f.Cases) != 0 {
		return proveCases(ctx, f)
	}
	if len(f.Goals) == 0 {
		return unknown(fmt.Errorf("no verification conditions"), f.Position)
	}
	if f.Heap != nil && f.Heap.Mathematical {
		return proveLinear(ctx, f, unknown(fmt.Errorf("raw mathematical heap"), f.Position))
	}
	if f.IndependentLinearGoals {
		return proveIndependentLinearGoals(ctx, f)
	}
	if f.Mathematical {
		return proveLinear(ctx, f, unknown(fmt.Errorf("raw unchecked mathematical integers"), f.Position))
	}
	if f.ExactCallContracts {
		return proveLinear(ctx, f, unknown(fmt.Errorf("unbounded arithmetic in a call contract"), f.Position))
	}
	// A raw checked loop's mathematical guard wraps in the finite model; only
	// the exact backend can check the body obligations under it.
	if f.HasCheckedLoopCut {
		return proveLinear(ctx, f, unknown(fmt.Errorf("unbounded arithmetic in a checked loop head"), f.Position))
	}
	if front.HasExactTerms(f.Assumptions) {
		return proveLinear(ctx, f, unknown(fmt.Errorf("unbounded arithmetic in requires"), f.Position))
	}
	x := make(map[*front.Expr]*bv.Expr)
	all := modelInputs(f)
	inputs := make([]*bv.Expr, len(all))
	for i, input := range all {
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
		out := unknown(fmt.Errorf("requires clauses have no satisfying input"), f.Position)
		out.InfeasiblePureEntry = r.Status == solver.UNSAT && f.RawPureBoolean
		return out
	}
	for _, g := range f.Goals {
		violation := &bv.Expr{Op: "not", Args: []*bv.Expr{convert(x, g.Condition)}}
		r, err := bv.Find(ctx, inputs, append(constraints, violation))
		if err != nil {
			return unknown(err, g.Position)
		}
		// Both branches below read one mapped outcome: UNSAT alone counts as
		// discharged, SAT alone as a refutation, and anything else stays
		// undecided and can never reach the "proved" return.
		outcome := solverOutcome(r.Status)
		if guard.GoalDecision(outcome) {
			continue
		}
		if outcome != guard.Refuted {
			return unknown(fmt.Errorf("no solver decision"), g.Position)
		}
		if err := replay(f, g, r.Values); err != nil {
			return unknown(fmt.Errorf("model replay: %w", err), g.Position)
		}
		if g.ModelBoundary {
			return proveLinear(ctx, f, unknown(fmt.Errorf("%s", g.Reason), g.Position))
		}
		out, err := failureModel(f, g, r.Values)
		if err != nil {
			return unknown(err, g.Position)
		}
		return out
	}
	return Outcome{Status: "proved", Reason: fmt.Sprintf("%d verification condition(s)", len(f.Goals)), Position: f.Position}
}

// Keep the independently replayed diagnostic for each closed entry clause.
// An impossible clause cannot be used to discard later clauses or make
// the body green. No closed quantified assumption flows into body checking.
// ConditionalProof remains distinct from an ordinary proved outcome. It
// represents only implication under a replayably inconsistent raw entry.
const ConditionalProof = "proved-conditionally"

func proveUniversalEntries(ctx context.Context, f front.Function) Outcome {
	var entries []UniversalEntryCheck
	var falseEntry, unresolved *Outcome
	for _, entry := range f.EntryUniversals {
		if len(entry.Goals) != 1 || len(entry.EntryUniversals) > 0 || len(entry.Dependencies) > 0 {
			return Outcome{Status: "unknown", Position: entry.Position, Reason: "invalid closed universal entry obligation", UniversalEntries: entries}
		}
		r := proveBody(ctx, entry)
		position := entry.Goals[0].Position
		entries = append(entries, UniversalEntryCheck{Position: position, Status: r.Status, Reason: r.Reason, Witness: r.AbstractModel})
		r.Position = position
		switch r.Status {
		case "proved":
		case "counterexample":
			if falseEntry == nil {
				falseEntry = &r
			}
		default:
			if unresolved == nil {
				unresolved = &r
			}
		}
	}
	if unresolved != nil {
		unresolved.Status = "unknown"
		unresolved.Reason = "closed universal requires not decided: " + unresolved.Reason
		unresolved.UniversalEntries = entries
		return *unresolved
	}
	f.EntryUniversals = nil
	if falseEntry == nil {
		out := proveBody(ctx, f)
		out.UniversalEntries = entries
		return out
	}
	// A refuted closed universal denotes false for every caller input.
	// Check the admitted verification conditions under that exact meaning,
	// without promoting the implication to an unconditional body proof.
	f.Assumptions = append(slices.Clone(f.Assumptions), &front.Expr{Op: "const"})
	out := proveLinearEntry(ctx, f, Outcome{Status: "unknown", Position: f.Position, Reason: "conditional raw body"}, true)
	out.UniversalEntries = entries
	if out.Status == "proved" {
		out.Status = ConditionalProof
		out.Reason = "body obligations hold under declared assumptions; entry infeasible (replayed false closed universal; not unconditional proof)"
	}
	out.AbstractModelKind = "universal-requires"
	out.AbstractModel = falseEntry.AbstractModel
	return out
}

// Independent array induction goals share input types but not solver
// definitions. Keeping unrelated clause atoms out of each query avoids
// exhausting bounded Boolean refinement on inactive proof cases.
func proveIndependentLinearGoals(ctx context.Context, f front.Function) Outcome {
	for _, g := range f.Goals {
		one := f
		one.Goals = []front.Goal{g}
		out := proveLinear(ctx, one, Outcome{Status: "unknown", Position: g.Position, Reason: g.Reason})
		if out.Status != "proved" {
			return out
		}
	}
	return Outcome{Status: "proved", Position: f.Position, Reason: fmt.Sprintf("%d exact independent array induction obligation(s)", len(f.Goals))}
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

func modelInputs(f front.Function) []*front.Expr {
	return slices.Concat(f.Inputs, f.CallResults)
}

// failureModel keeps a summary-derived witness out of the concrete input
// channel. A call-site obligation that mentions no abstract result can still
// report a source-term counterexample (for example, the first call's requires).
func failureModel(f front.Function, g front.Goal, values map[string]uint64) (Outcome, error) {
	out := Outcome{Status: "counterexample", Reason: g.Reason, Position: g.Position, Callee: g.Callee}
	if g.Abstract {
		out.Status = "unknown"
		out.Reason += ": not proved from the loop invariants"
		return out, nil
	}
	if f.Heap != nil {
		witness, err := heapWitness(f.Heap, values)
		out.AbstractModel, out.AbstractModelKind = witness, "heap"
		return out, err
	}
	params := make([]Parameter, 0, len(f.Inputs))
	for _, param := range f.Inputs {
		if strings.Contains(param.Name, "#") {
			continue // loop-head values are not source parameters
		}
		params = append(params, Parameter{Name: param.Name, Value: format(param, values[param.Name])})
	}
	results := usedCallResults(f, g.Condition)
	if len(results) == 0 {
		out.Parameters = params
		return out, nil
	}
	out.Status = "unknown"
	out.Reason += "; abstract call model, not a concrete counterexample"
	out.AbstractModel = params
	out.AbstractModelKind = "call"
	for _, result := range results {
		out.AbstractModel = append(out.AbstractModel, Parameter{Name: result.Name, Value: format(result, values[result.Name])})
	}
	return out, nil
}

func usedCallResults(f front.Function, condition *front.Expr) []*front.Expr {
	if len(f.CallResults) == 0 {
		return nil
	}
	seen := make(map[*front.Expr]bool)
	stack := []*front.Expr{condition}
	for len(stack) != 0 {
		e := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if !seen[e] {
			seen[e] = true
			stack = append(stack, e.Args...)
		}
	}
	var used []*front.Expr
	for _, result := range f.CallResults {
		if seen[result] {
			used = append(used, result)
		}
	}
	return used
}

func format(e *front.Expr, raw uint64) string {
	switch {
	case e.Width == 0:
		return strconv.FormatBool(raw != 0)
	case e.Signed:
		return strconv.FormatInt(int64(raw<<(64-e.Width))>>(64-e.Width), 10)
	default:
		return strconv.FormatUint(raw, 10)
	}
}
