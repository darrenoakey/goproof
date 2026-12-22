package nativegobra

import (
	"context"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/lia"
)

// proveLinear is invoked only after the finite path signals a model
// boundary. It rechecks the whole function, including nonvacuity and ALL
// executable range conditions; it never treats a failed boundary as a proof.
func proveLinear(ctx context.Context, f front.Function, boundary Outcome) Outcome {
	return proveLinearEntry(ctx, f, boundary, false)
}

// An empty entry is admissible only for explicitly conditional raw obligations.
// Even then, translate and query every goal; an unsupported body is not proof.
func proveLinearEntry(ctx context.Context, f front.Function, boundary Outcome, conditional bool) Outcome {
	unknown := func(err error) Outcome {
		boundary.Reason += "; exact linear translation: " + err.Error()
		return boundary
	}
	e := linearEncoder{
		linear: make(map[*front.Expr]affine), bools: make(map[*front.Expr]solver.Literal),
		declared: make(map[*front.Expr]binding), atomIDs: make(map[string]solver.Literal), yes: 1,
		cnf: solver.CNF{Variables: 1, Clauses: [][]solver.Literal{{1}}},
	}
	for _, x := range modelInputs(f) {
		if err := e.declare(x); err != nil {
			return unknown(err)
		}
	}
	for _, a := range f.Assumptions {
		y, err := e.boolean(a, 0)
		if err != nil {
			return unknown(err)
		}
		e.add(y)
	}
	if sat, err := e.query(ctx, 0); err != nil {
		return unknown(err)
	} else {
		emptyAllowed := conditional && sat.Status == solver.UNSAT
		if sat.Status != solver.SAT && !emptyAllowed {
			return unknown(fmt.Errorf("requires clauses have no satisfying input"))
		}
	}
	for _, g := range f.Goals {
		if g.ModelBoundary {
			// Model boundaries are artificial range conditions in the finite
			// representation. They apply to exact arithmetic operations only;
			// conversions keep an explicit boundary unless lifted soundly.
			if !strings.HasSuffix(g.Reason, ": conv") {
				continue
			}
		}
		y, err := e.boolean(g.Condition, 0)
		if err != nil {
			return unknown(err)
		}
		r, err := e.query(ctx, -y)
		if err != nil {
			return unknown(err)
		}
		if r.Status == solver.UNSAT {
			continue
		}
		if r.Status != solver.SAT {
			return unknown(fmt.Errorf("no decision"))
		}
		if g.ModelBoundary {
			return unknown(fmt.Errorf("logical conversion outside known range"))
		}
		all := modelInputs(f)
		values := make(map[string]uint64, len(all))
		mathValues := make(map[string]*big.Int)
		for _, x := range all {
			v, err := e.declared[x].value(r)
			if err != nil {
				return unknown(err)
			}
			values[x.Name] = bitsOf(v, x.Width)
			if x.MathInt {
				mathValues[x.Name] = v
			}
		}
		if err := replayWithMath(f, g, values, true, mathValues); err != nil {
			return unknown(fmt.Errorf("independent exact model replay: %w", err))
		}
		// A refuted Gobra loop-head obligation of a raw checked loop. Only a
		// goal stamped in the loop body with an overflow reason qualifies;
		// the loop's exit path shares the guard term and never does.
		if g.SearchExitCut && g.Abstract && g.Reason == "assertion" {
			return searchExitRefutation(f, g, values, mathValues)
		}
		if g.LoopHeadCut && g.Abstract && strings.HasPrefix(g.Reason, "integer overflow:") {
			if out, ok := loopHeadOutcome(f, g, values); ok {
				return out
			}
		}
		if f.Heap != nil && f.Heap.Mathematical {
			model, err := heapWitnessWithMath(f.Heap, values, mathValues)
			if err != nil {
				return unknown(err)
			}
			return Outcome{Status: "counterexample", Reason: g.Reason, Position: g.Position, AbstractModel: model, AbstractModelKind: "heap-mathematical"}
		}
		if f.Mathematical {
			return mathematicalFailure(f, g, values, mathValues)
		}
		out, err := failureModel(f, g, values)
		if err != nil {
			return unknown(err)
		}
		return out
	}
	if f.Heap != nil && f.Heap.Mathematical {
		return Outcome{Status: "proved", Reason: "exact linear raw mathematical heap verification conditions (no Go overflow guarantee)", Position: f.Position}
	}
	if f.Mathematical {
		return Outcome{Status: "proved", Reason: "exact linear raw mathematical integer verification conditions (no Go overflow guarantee)", Position: f.Position}
	}
	return Outcome{Status: "proved", Reason: "exact linear verification conditions with checked machine arithmetic", Position: f.Position}
}

// mathematicalFailure reports a replayed model in Gobra's unbounded Int
// interpretation. It is an abstract (mathematical) model, never a Go input;
// a goal resting on a loop-head cut stays unknown.
func mathematicalFailure(f front.Function, g front.Goal, values map[string]uint64, mathValues map[string]*big.Int) Outcome {
	out := Outcome{Status: "counterexample", Reason: g.Reason, Position: g.Position, AbstractModelKind: "mathematical"}
	if g.Abstract {
		out.Status = "unknown"
		out.Reason += ": not proved from the loop invariants"
		return out
	}
	if len(usedCallResults(f, g.Condition)) != 0 {
		out.Status = "unknown"
		out.Reason += "; abstract call model, not a concrete counterexample"
		out.AbstractModelKind = ""
		return out
	}
	for _, in := range f.Inputs {
		if strings.Contains(in.Name, "#") {
			continue // loop-head values are not source parameters
		}
		value := format(in, values[in.Name])
		if v := mathValues[in.Name]; in.MathInt && v != nil {
			value = v.String()
		}
		out.AbstractModel = append(out.AbstractModel, Parameter{Name: in.Name, Value: value})
	}
	return out
}

func bitsOf(v *big.Int, width int) uint64 {
	if width == 0 {
		return v.Uint64()
	}
	return new(big.Int).Mod(v, power(width)).Uint64()
}

func power(width int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(width)) }

func intBound(t *front.Expr) (lo, hi *big.Int) {
	if t.Signed {
		p := power(t.Width - 1)
		return new(big.Int).Neg(p), new(big.Int).Sub(p, big.NewInt(1))
	}
	return new(big.Int), new(big.Int).Sub(power(t.Width), big.NewInt(1))
}

type binding struct {
	boolean solver.Literal
	integer int
}

func (r binding) value(result lia.Assignment) (*big.Int, error) {
	if r.boolean != 0 {
		v, ok := result.Boolean.Value(r.boolean)
		if !ok {
			return nil, fmt.Errorf("model missing Boolean value")
		}
		if v {
			return big.NewInt(1), nil
		}
		return new(big.Int), nil
	}
	v, ok := result.Integers.Value(r.integer)
	if !ok {
		return nil, fmt.Errorf("model missing integer value")
	}
	return v, nil
}

type atom struct {
	lit solver.Literal
	row affine
}

type linearEncoder struct {
	cnf      solver.CNF
	yes      solver.Literal
	atoms    []atom
	atomIDs  map[string]solver.Literal
	ints     int
	linear   map[*front.Expr]affine
	bools    map[*front.Expr]solver.Literal
	declared map[*front.Expr]binding
}

func (e *linearEncoder) declare(a *front.Expr) error {
	if a.Op != "var" || a.Width < 0 || a.Width > 64 || a.Width == 0 && a.Signed {
		return fmt.Errorf("invalid input declaration")
	}
	if a.Width == 0 {
		v := e.fresh()
		e.bools[a], e.declared[a] = v, binding{boolean: v}
		return nil
	}
	e.declared[a] = binding{integer: e.ints}
	v := e.freshInt()
	e.linear[a] = v
	if !a.MathInt {
		e.add(e.rangeOf(v, a))
	}
	return nil
}

func (e *linearEncoder) query(ctx context.Context, last solver.Literal) (lia.Assignment, error) {
	cnf := e.cnf
	if last != 0 {
		cnf.Clauses = append(cnf.Clauses[:len(cnf.Clauses):len(cnf.Clauses)], []solver.Literal{last})
	}
	atoms := make([]lia.Atom, len(e.atoms))
	for i, a := range e.atoms {
		v := make([]*big.Int, e.ints)
		for k, c := range a.row.coeff {
			v[k] = c
		}
		atoms[i] = lia.Atom{Variable: a.lit, Constraint: lia.Inequality{Coeff: v, Bound: new(big.Int).Neg(a.row.n)}}
	}
	return lia.Find(ctx, lia.Formula{Integers: e.ints, Boolean: cnf, Atoms: atoms})
}

func (e *linearEncoder) fresh() solver.Literal {
	e.cnf.Variables++
	return solver.Literal(e.cnf.Variables)
}

func (e *linearEncoder) freshInt() affine {
	v := affine{n: new(big.Int), coeff: map[int]*big.Int{e.ints: big.NewInt(1)}}
	e.ints++
	return v
}

func (e *linearEncoder) add(x ...solver.Literal) { e.cnf.Clauses = append(e.cnf.Clauses, x) }

func (e *linearEncoder) and(a, b solver.Literal) solver.Literal {
	switch {
	case a == -e.yes || b == -e.yes || a == -b:
		return -e.yes
	case a == e.yes || a == b:
		return b
	case b == e.yes:
		return a
	}
	v := e.fresh()
	e.add(-v, a)
	e.add(-v, b)
	e.add(v, -a, -b)
	return v
}

func (e *linearEncoder) or(a, b solver.Literal) solver.Literal { return -e.and(-a, -b) }

func (e *linearEncoder) le(diff affine) solver.Literal {
	if len(diff.coeff) == 0 {
		if diff.n.Sign() <= 0 {
			return e.yes
		}
		return -e.yes
	}
	k := atomKey(diff)
	if x := e.atomIDs[k]; x != 0 {
		return x
	}
	x := e.fresh()
	e.atomIDs[k] = x
	e.atoms = append(e.atoms, atom{lit: x, row: diff})
	return x
}

func (e *linearEncoder) rangeOf(v affine, target *front.Expr) solver.Literal {
	lo, hi := intBound(target)
	return e.and(e.le(sub(number(lo), v)), e.le(sub(v, number(hi))))
}

func (e *linearEncoder) eq(a, b affine) solver.Literal {
	return e.and(e.le(sub(a, b)), e.le(sub(b, a)))
}

// Stable keys avoid a proliferation of equivalent assignments to syntactically
// repeated predicates when the Boolean layer refines against integer theory.
func atomKey(a affine) string {
	ids := make([]int, 0, len(a.coeff))
	for id := range a.coeff {
		ids = append(ids, id)
	}
	slices.Sort(ids)
	var key strings.Builder
	key.WriteString(a.n.String())
	for _, id := range ids {
		key.WriteByte('|')
		key.WriteString(strconv.Itoa(id))
		key.WriteByte(':')
		key.WriteString(a.coeff[id].String())
	}
	return key.String()
}

// The model has already replayed the exact prefix/exit terms. It witnesses
// the array states admitted by the Gobra loop cut, not execution from the
// discarded pre-cut array contents. Include only inputs used by this check.
func searchExitRefutation(f front.Function, g front.Goal, values map[string]uint64, exact map[string]*big.Int) Outcome {
	out := Outcome{Status: "abstract-counterexample", Reason: g.Reason, Position: g.Position, AbstractModelKind: "gobra-array-search-exit"}
	for _, v := range f.Inputs {
		if !conditionUses(g.Condition, v) {
			continue
		}
		text := format(v, values[v.Name])
		if v.MathInt {
			text = exact[v.Name].String()
		}
		out.AbstractModel = append(out.AbstractModel, Parameter{Name: v.Name, Value: text})
	}
	if len(out.AbstractModel) == 0 {
		out.Status = "unknown"
		out.Reason = "array search exit replay contained no cut bindings"
		out.AbstractModelKind = ""
	}
	return out
}

func conditionUses(e, target *front.Expr) bool {
	seen := map[*front.Expr]bool{}
	var has func(*front.Expr) bool
	has = func(x *front.Expr) bool {
		if x == target {
			return true
		}
		if x == nil || seen[x] {
			return false
		}
		seen[x] = true
		for _, a := range x.Args {
			if has(a) {
				return true
			}
		}
		return false
	}
	return has(e)
}
