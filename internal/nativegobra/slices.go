package nativegobra

import (
	"context"
	"fmt"
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/internal/guard"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/lia"
)

// sliceLoopModel marks a counterexample that starts from an arbitrary loop
// state. It refutes the obligation Gobra checks, not an execution.
const sliceLoopModel = "gobra-slice-loop"

// proveSlices checks the points of a function in order and stops at the first
// that is not proved. Proof and refutation are separate questions: a point is
// proved for every length, or refuted at one length, or else unknown.
func proveSlices(ctx context.Context, f front.Function) Outcome {
	unknown := func(at front.Obligation, why string) Outcome {
		return Outcome{Status: "unknown", Position: at.Position, Reason: at.Reason + ": " + why}
	}
	possible := false
	for _, q := range f.Slices.Entry {
		if possible {
			break
		}
		status, _, err := decideQuery(ctx, q)
		possible = err == nil && solverOutcome(status) == guard.Refuted // a state exists
	}
	if !possible {
		return unknown(front.Obligation{Position: f.Position, Reason: "slice requires"}, "no satisfying input was found")
	}
	for _, o := range f.Slices.Obligations {
		status, _, why := decideQuery(ctx, o.Proof)
		if why == nil && guard.GoalDecision(solverOutcome(status)) {
			continue
		}
		for n, q := range o.Instances {
			status, model, err := decideQuery(ctx, q)
			if err != nil {
				why = err
			}
			if err != nil || solverOutcome(status) != guard.Refuted {
				continue
			}
			out := Outcome{Status: "counterexample", Position: o.Position, Reason: o.Reason, Callee: o.Callee, AbstractModelKind: "mathematical", AbstractModel: model}
			if len(o.Instances) > 1 {
				out.AbstractModel = append([]Parameter{{Name: "(slice length)", Value: fmt.Sprint(n)}}, model...)
			}
			if o.Abstract {
				out.Status, out.AbstractModelKind = "abstract-counterexample", sliceLoopModel
			}
			return out
		}
		if why != nil {
			return unknown(o, why.Error())
		}
		return unknown(o, fmt.Sprintf("not proved, and no counterexample with fewer than %d elements", max(len(o.Instances), 1)))
	}
	return Outcome{Status: "proved", Position: f.Position, Reason: fmt.Sprintf("%d exact linear slice condition(s), for every length", len(f.Slices.Obligations))}
}

// A sliceNode is a condition in negation normal form. le and eq compare x
// with zero.
type sliceNode struct {
	op   string // true, false, le, eq, or, and
	x    affine
	args []sliceNode
}

// decideQuery finds a solution, or shows there is none. It splits only on a
// disjunction that the current integer solution violates. A solution is checked
// against the query as given; the lack of one rests on the integer solver.
func decideQuery(ctx context.Context, q front.Query) (solver.Status, []Parameter, error) {
	ids := make(map[*front.Expr]int, len(q.Inputs))
	for i, x := range q.Inputs {
		ids[x] = i
	}
	nodes := make([]sliceNode, len(q.Assumptions))
	for i, a := range q.Assumptions {
		var err error
		if nodes[i], err = sliceTree(a, ids); err != nil {
			return solver.Unknown, nil, err
		}
	}
	s := &sliceSearch{ctx: ctx, vars: len(q.Inputs), left: 20_000}
	values, err := s.solve(sliceState{fixed: map[int]affine{}}, nodes)
	if err != nil {
		return solver.Unknown, nil, err
	}
	if values == nil {
		return solver.UNSAT, nil, nil
	}
	for _, n := range nodes {
		if !n.holds(values) {
			return solver.Unknown, nil, fmt.Errorf("slice solution does not satisfy its query")
		}
	}
	model := make([]Parameter, len(q.Inputs))
	for i, x := range q.Inputs {
		model[i] = Parameter{Name: x.Name, Value: values[i].String()}
	}
	return solver.SAT, model, nil
}

func sliceTree(e *front.Expr, ids map[*front.Expr]int) (sliceNode, error) {
	switch e.Op {
	case "const":
		return sliceNode{op: map[bool]string{true: "true", false: "false"}[e.Bits != 0]}, nil
	case "and", "or":
		n := sliceNode{op: e.Op}
		for _, a := range e.Args {
			k, err := sliceTree(a, ids)
			if err != nil {
				return n, err
			}
			n.args = append(n.args, k)
		}
		return n, nil
	case "le", "eq", "ne":
		x, err := sliceSum(e.Args[0], ids)
		if err != nil {
			return sliceNode{}, err
		}
		if e.Op != "ne" {
			return sliceNode{op: e.Op, x: x}, nil
		}
		one := number(big.NewInt(1))
		return sliceNode{op: "or", args: []sliceNode{{op: "le", x: add(x, one)}, {op: "le", x: sub(one, x)}}}, nil
	}
	return sliceNode{}, fmt.Errorf("unsupported slice condition %q", e.Op)
}

func sliceSum(e *front.Expr, ids map[*front.Expr]int) (affine, error) {
	switch e.Op {
	case "const":
		return number(big.NewInt(int64(e.Bits))), nil
	case "var":
		if i, ok := ids[e]; ok {
			return affine{n: new(big.Int), coeff: map[int]*big.Int{i: big.NewInt(1)}}, nil
		}
	case "add", "mul":
		a, err := sliceSum(e.Args[0], ids)
		if err != nil {
			return a, err
		}
		b, err := sliceSum(e.Args[1], ids)
		if err != nil {
			return b, err
		}
		if e.Op == "add" {
			return add(a, b), nil
		}
		if len(a.coeff) == 0 {
			return scale(b, a.n), nil
		}
	}
	return affine{}, fmt.Errorf("unsupported slice term %q", e.Op)
}

func (n sliceNode) holds(v []*big.Int) bool {
	switch n.op {
	case "true":
		return true
	case "and":
		return !slices.ContainsFunc(n.args, func(a sliceNode) bool { return !a.holds(v) })
	case "or":
		return slices.ContainsFunc(n.args, func(a sliceNode) bool { return a.holds(v) })
	case "le":
		return evaluate(n.x, v).Sign() <= 0
	case "eq":
		return evaluate(n.x, v).Sign() == 0
	}
	return false
}

func evaluate(x affine, v []*big.Int) *big.Int {
	sum := new(big.Int).Set(x.n)
	for i, c := range x.coeff {
		sum.Add(sum, new(big.Int).Mul(c, v[i]))
	}
	return sum
}

// sliceState is one branch: variables replaced by an equation, inequalities
// x <= 0 over the rest, and disjunctions still open.
type sliceState struct {
	fixed map[int]affine // no value mentions a fixed variable
	rows  []affine
	open  []sliceNode
}

type sliceSearch struct {
	ctx  context.Context
	vars int
	left int
}

func (s sliceState) reduce(x affine) affine {
	for i, c := range x.coeff {
		if v, ok := s.fixed[i]; ok {
			x = add(add(x, scale(affine{n: new(big.Int), coeff: map[int]*big.Int{i: c}}, big.NewInt(-1))), scale(v, c))
		}
	}
	return x
}

func constantAffine(x affine) bool {
	for _, c := range x.coeff {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

// simplify applies what is fixed to n and decides what became constant.
func (s sliceState) simplify(n sliceNode) sliceNode {
	verdict := func(b bool) sliceNode { return sliceNode{op: map[bool]string{true: "true", false: "false"}[b]} }
	switch n.op {
	case "le", "eq":
		n.x = s.reduce(n.x)
		if constantAffine(n.x) {
			return verdict(n.x.n.Sign() == 0 || n.op == "le" && n.x.n.Sign() < 0)
		}
	case "and", "or":
		unit := verdict(n.op == "and").op
		var args []sliceNode
		for _, a := range n.args {
			a = s.simplify(a)
			if a.op == unit {
				continue
			}
			if a.op == "true" || a.op == "false" {
				return a
			}
			args = append(args, a)
		}
		if len(args) == 0 {
			return sliceNode{op: unit}
		}
		if len(args) == 1 {
			return args[0]
		}
		n.args = args
	}
	return n
}

// solve returns values for all variables, or nil when there are none.
func (s *sliceSearch) solve(st sliceState, todo []sliceNode) ([]*big.Int, error) {
	if s.left--; s.left < 0 {
		return nil, fmt.Errorf("slice search: %w", solver.ErrLimit)
	}
	if err := s.ctx.Err(); err != nil {
		return nil, err
	}
	fixed := make(map[int]affine, len(st.fixed))
	for k, v := range st.fixed {
		fixed[k] = v
	}
	st = sliceState{fixed: fixed, rows: slices.Clone(st.rows), open: slices.Clone(st.open)}
	// Settle everything that needs no choice.
	for len(todo) > 0 {
		n := st.simplify(todo[0])
		todo = todo[1:]
		changed := false
		switch n.op {
		case "true":
		case "false":
			return nil, nil
		case "and":
			todo = append(slices.Clone(n.args), todo...)
		case "or":
			st.open = append(st.open, n)
		case "le":
			st.rows = append(st.rows, tighten(n.x))
		case "eq":
			// c1*x1 + .. + n == 0 needs n divisible by the common divisor.
			if g := commonDivisor(n.x); g.Cmp(big.NewInt(1)) > 0 {
				if new(big.Int).Rem(n.x.n, g).Sign() != 0 {
					return nil, nil
				}
				n.x = divided(n.x, g, new(big.Int).Quo(n.x.n, g))
			}
			unit := -1
			for i, c := range n.x.coeff {
				if c.CmpAbs(big.NewInt(1)) == 0 && (unit < 0 || i < unit) {
					unit = i
				}
			}
			if unit < 0 {
				st.rows = append(st.rows, n.x, scale(n.x, big.NewInt(-1)))
				break
			}
			// c*u + rest == 0 with c = 1 or -1, so u = -c*rest.
			c := n.x.coeff[unit]
			just := affine{n: new(big.Int), coeff: map[int]*big.Int{unit: c}}
			one := sliceState{fixed: map[int]affine{unit: scale(sub(n.x, just), new(big.Int).Neg(c))}}
			for k, v := range st.fixed {
				st.fixed[k] = one.reduce(v)
			}
			st.fixed[unit] = one.fixed[unit]
			for i, r := range st.rows {
				st.rows[i] = tighten(one.reduce(r))
			}
			changed = true
		}
		if changed || len(todo) == 0 {
			// A disjunction may have lost all but one of its cases.
			var open []sliceNode
			for _, o := range st.open {
				if o = st.simplify(o); o.op == "or" {
					open = append(open, o)
				} else if o.op != "true" {
					todo = append(todo, o)
				}
			}
			st.open = open
		}
	}
	if i, j := oppositeRows(st.rows); i >= 0 {
		same := sliceNode{op: "eq", x: st.rows[i]}
		st.rows = slices.Delete(slices.Delete(st.rows, j, j+1), i, i+1)
		return s.solve(st, []sliceNode{same})
	}
	values, err := s.integers(st)
	if values == nil || err != nil {
		return nil, err
	}
	pick := -1
	for i, o := range st.open {
		if !o.holds(values) && (pick < 0 || len(o.args) < len(st.open[pick].args)) {
			pick = i
		}
	}
	if pick < 0 {
		return values, nil
	}
	choices := st.open[pick].args
	st.open = slices.Delete(slices.Clone(st.open), pick, pick+1)
	for _, c := range choices {
		found, err := s.solve(st, []sliceNode{c})
		if found != nil || err != nil {
			return found, err
		}
	}
	return nil, nil
}

// commonDivisor is the greatest one of the coefficients, or 0 without any.
func commonDivisor(x affine) *big.Int {
	g := new(big.Int)
	for _, c := range x.coeff {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
	}
	return g
}

func divided(x affine, g, n *big.Int) affine {
	out := affine{n: n, coeff: make(map[int]*big.Int, len(x.coeff))}
	for i, c := range x.coeff {
		if c.Sign() != 0 {
			out.coeff[i] = new(big.Int).Quo(c, g)
		}
	}
	return out
}

// tighten divides g*(..) + n <= 0 by g and rounds n/g up. The integer solutions
// are the same; rational ones between them, which can send branch and bound off
// without end, are gone.
func tighten(x affine) affine {
	g := commonDivisor(x)
	if g.Cmp(big.NewInt(1)) <= 0 {
		return x
	}
	up := new(big.Int).Neg(new(big.Int).Div(new(big.Int).Neg(x.n), g)) // Div rounds down, as g > 0
	return divided(x, g, up)
}

// oppositeRows finds x <= 0 and -x <= 0 where the equation can be solved for a
// variable.
func oppositeRows(rows []affine) (int, int) {
	for i, a := range rows {
		unit := false
		for _, c := range a.coeff {
			unit = unit || c.CmpAbs(big.NewInt(1)) == 0
		}
		if !unit {
			continue
		}
		for j := i + 1; j < len(rows); j++ {
			if sum := add(a, rows[j]); sum.n.Sign() == 0 && constantAffine(sum) {
				return i, j
			}
		}
	}
	return -1, -1
}

// integers solves the inequalities alone and extends the answer to the
// variables that were replaced.
func (s *sliceSearch) integers(st sliceState) ([]*big.Int, error) {
	column := map[int]int{}
	var rows []affine
	for _, r := range st.rows {
		if constantAffine(r) {
			if r.n.Sign() > 0 {
				return nil, nil
			}
			continue
		}
		rows = append(rows, r)
		for i, c := range r.coeff {
			if _, ok := column[i]; !ok && c.Sign() != 0 {
				column[i] = len(column)
			}
		}
	}
	in := make([]lia.Inequality, len(rows))
	for k, r := range rows {
		coeff := make([]*big.Int, len(column))
		for i, c := range r.coeff {
			if c.Sign() != 0 {
				coeff[column[i]] = c
			}
		}
		in[k] = lia.Inequality{Coeff: coeff, Bound: new(big.Int).Neg(r.n)}
	}
	result, err := lia.Solve(s.ctx, len(column), in)
	if err != nil {
		return nil, err
	}
	switch solverOutcome(result.Status) {
	case guard.Discharged:
		return nil, nil
	case guard.Refuted:
	default:
		return nil, fmt.Errorf("the integer solver did not decide the slice rows")
	}
	values := make([]*big.Int, s.vars)
	for i := range values {
		values[i] = new(big.Int)
		if k, ok := column[i]; ok {
			v, known := result.Model.Value(k)
			if !known {
				return nil, fmt.Errorf("integer model is incomplete")
			}
			values[i] = v
		}
	}
	for i, x := range st.fixed {
		values[i] = evaluate(x, values)
	}
	return values, nil
}
