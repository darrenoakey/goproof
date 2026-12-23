// Package smt answers whether assumptions imply a proposition, over the terms
// of package logic. It proposes truth values with a SAT solver and refutes them
// with congruence closure, exact simplex and valid lemmas. A counterexample is
// reported only after logic.Replay has confirmed it.
package smt

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"time"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/logic"
)

// Query asks whether every interpretation satisfying Assume satisfies Prove.
type Query struct {
	Assume []*logic.Term
	Prove  *logic.Term
}

// Verdict is one of three answers. The zero value is Unknown.
type Verdict string

const (
	Unknown        Verdict = ""
	Holds          Verdict = "HOLDS"
	Counterexample Verdict = "COUNTEREXAMPLE"
)

// Cause classifies an Unknown.
type Cause string

const (
	CauseInput       Cause = "input"
	CauseUnsupported Cause = "unsupported"
	CauseLimit       Cause = "limit"
	CauseCanceled    Cause = "canceled"
	CauseIncomplete  Cause = "incomplete"
	CauseInternal    Cause = "internal"
)

// Limits bounds the work of one Check. Every field must be positive.
type Limits struct {
	Time      time.Duration
	Rounds    int
	Terms     int
	Clauses   int
	Pivots    int
	Bits      int
	Instances int
	Elements  int
}

// DefaultLimits suits an interactive verifier.
func DefaultLimits() Limits {
	return Limits{
		Time: 10 * time.Second, Rounds: 4_000, Terms: 40_000, Clauses: 200_000,
		Pivots: 200_000, Bits: 4_096, Instances: 5_000, Elements: 100_000,
	}
}

// Usage is the work done.
type Usage struct{ Rounds, Terms, Clauses, Pivots, Instances int }

// Answer is the result of Check. Model is set only for Counterexample, and
// Cause and Reason only for Unknown.
type Answer struct {
	Verdict Verdict
	Model   *logic.Model
	Cause   Cause
	Reason  string
	Used    Usage
}

// stop ends a check with an Unknown.
type stop struct {
	cause  Cause
	reason string
}

func (s *stop) Error() string { return string(s.cause) + ": " + s.reason }

func overLimit(field string) error { return &stop{CauseLimit, "Limits." + field} }

// Check answers q. It adds terms to b, so b must not be used concurrently.
func Check(ctx context.Context, b *logic.Builder, q Query, lim Limits) Answer {
	if err := validate(b, q, lim); err != nil {
		return Answer{Cause: CauseInput, Reason: err.Error()}
	}
	inner, cancel := context.WithTimeout(ctx, lim.Time)
	defer cancel()
	e := newEngine(inner, b, lim)
	v, m, err := e.solve(q)
	if b.Err() != nil {
		v, m, err = Unknown, nil, fmt.Errorf("a lemma was built wrongly: %w", b.Err())
	}
	a := Answer{Used: Usage{
		Rounds: e.rounds, Terms: len(e.terms), Clauses: len(e.clauses),
		Pivots: lim.Pivots - max(e.sx.pivots, 0), Instances: e.instances,
	}}
	var s *stop
	switch {
	case err == nil && v == Holds && m == nil:
		a.Verdict = Holds
	case err == nil && v == Counterexample && m != nil:
		a.Verdict, a.Model = Counterexample, m
	case err == nil:
		a.Cause, a.Reason = CauseInternal, "the search ended without a verdict"
	case ctx.Err() != nil:
		a.Cause, a.Reason = CauseCanceled, ctx.Err().Error()
	case errors.As(err, &s):
		a.Cause, a.Reason = s.cause, s.reason
	case inner.Err() != nil:
		a.Cause, a.Reason = CauseLimit, "Limits.Time"
	case errors.Is(err, errPivots) || errors.Is(err, errBits):
		a.Cause, a.Reason = CauseLimit, "Limits."+err.Error()
	case errors.Is(err, solver.ErrLimit) || errors.Is(err, context.DeadlineExceeded):
		a.Cause, a.Reason = CauseLimit, "the SAT solver: "+err.Error()
	default:
		a.Cause, a.Reason = CauseInternal, err.Error()
	}
	return a
}

func validate(b *logic.Builder, q Query, lim Limits) error {
	if b == nil {
		return errors.New("no builder")
	}
	if err := b.Err(); err != nil {
		return fmt.Errorf("a term was built wrongly: %w", err)
	}
	if err := b.Complete(); err != nil {
		return err
	}
	for _, n := range []int{int(min(lim.Time, 1)), lim.Rounds, lim.Terms, lim.Clauses, lim.Pivots, lim.Bits, lim.Instances, lim.Elements} {
		if n <= 0 {
			return errors.New("every limit must be positive")
		}
	}
	for _, t := range append(slices.Clone(q.Assume), q.Prove) {
		if !b.Owns(t) {
			return errors.New("the query has a term which this builder did not make")
		}
		if t.Sort().Kind() != logic.KindBool || !t.Closed() {
			return fmt.Errorf("%s is not a closed proposition", t)
		}
	}
	return nil
}

type engine struct {
	ctx       context.Context
	b         *logic.Builder
	lim       Limits
	rounds    int
	instances int

	terms   []*logic.Term // registered, operands first
	node    map[*logic.Term]int
	args    [][]int
	heads   []string
	lits    map[*logic.Term]solver.Literal // propositions other than negations
	vars    int
	clauses [][]solver.Literal
	known   map[*logic.Term]bool // lemmas already added
	defined int                  // terms[:defined] have their definitions
	leaves  map[*logic.Term]int  // simplex variables
	// witnessed terms already have the fresh constant which explains them.
	witnessed map[*logic.Term]bool
	// refuters are the constants for which the body of a quantifier is false
	// if the quantifier is.
	refuters map[*logic.Term][]*logic.Term
	inferred map[*logic.Term][][]*logic.Term // triggers, for quantifiers without
	sx       *simplex

	// The present candidate.
	sat      solver.Model
	cc       *closure
	vals     []*big.Rat
	building map[int]bool        // classes whose value is being made
	memo     map[int]logic.Value // values of collections by class
}

func newEngine(ctx context.Context, b *logic.Builder, lim Limits) *engine {
	return &engine{
		ctx: ctx, b: b, lim: lim,
		node: make(map[*logic.Term]int), lits: make(map[*logic.Term]solver.Literal),
		known: make(map[*logic.Term]bool), leaves: make(map[*logic.Term]int),
		witnessed: make(map[*logic.Term]bool), refuters: make(map[*logic.Term][]*logic.Term),
		inferred: make(map[*logic.Term][][]*logic.Term),
		sx:       newSimplex(lim.Pivots, lim.Bits, ctx.Err),
	}
}

// solve returns Holds, or Counterexample with a confirmed model, or an error.
func (e *engine) solve(q Query) (Verdict, *logic.Model, error) {
	// The closure needs both truth values, and Not(False) is just True, so the
	// literal of False is fixed by hand.
	if err := e.register(e.b.False()); err != nil {
		return Unknown, nil, err
	}
	if err := e.clause([]solver.Literal{-e.literal(e.b.False())}); err != nil {
		return Unknown, nil, err
	}
	for _, t := range append([]*logic.Term{e.b.True(), e.b.Not(q.Prove)}, q.Assume...) {
		if err := e.assert(t); err != nil {
			return Unknown, nil, err
		}
	}
	for ; ; e.rounds++ {
		if e.rounds >= e.lim.Rounds {
			return Unknown, nil, overLimit("Rounds")
		}
		for ; e.defined < len(e.terms); e.defined++ {
			if err := e.define(e.terms[e.defined]); err != nil {
				return Unknown, nil, err
			}
		}
		r, err := solver.Solve(e.ctx, solver.CNF{Variables: e.vars, Clauses: e.clauses})
		if err != nil {
			return Unknown, nil, err
		}
		switch r.Status {
		case solver.UNSAT:
			return Holds, nil, nil
		case solver.SAT:
			e.sat = r.Model
		default:
			return Unknown, nil, errors.New("the SAT solver gave no verdict")
		}
		if conflict, err := e.refute(); err != nil {
			return Unknown, nil, err
		} else if conflict != nil {
			if err := e.clause(conflict); err != nil {
				return Unknown, nil, err
			}
			continue
		}
		more, err := e.refine()
		if err != nil {
			return Unknown, nil, err
		}
		if more {
			continue
		}
		m, again, err := e.confirm(q)
		if err != nil {
			return Unknown, nil, err
		}
		if again {
			continue
		}
		return Counterexample, m, nil
	}
}

// refine adds facts that the candidate lacks, cheapest first, and reports
// whether there were any.
func (e *engine) refine() (bool, error) {
	for _, stage := range []func() error{
		e.branch, e.acyclic, e.ranks, e.witnesses, e.options, e.positions, e.absences, e.elements,
		e.materialise, e.counts, e.sizes, e.distinguish, e.agree, e.instantiate,
		e.products,
	} {
		terms, lemmas := len(e.terms), len(e.known)
		if err := stage(); err != nil {
			return false, err
		}
		if len(e.terms) > terms || len(e.known) > lemmas {
			return true, nil
		}
	}
	return false, nil
}

func (e *engine) clause(c []solver.Literal) error {
	if len(e.clauses) >= e.lim.Clauses {
		return overLimit("Clauses")
	}
	e.clauses = append(e.clauses, c)
	return nil
}

// register makes a closed term and its operands known to the procedures.
func (e *engine) register(t *logic.Term) error {
	if _, ok := e.node[t]; ok {
		return nil
	}
	operands := t.Args()
	if t.Op() == logic.OpForall {
		operands = nil // the body has free variables; its instances count
	}
	args := make([]int, len(operands))
	for i, a := range operands {
		if err := e.register(a); err != nil {
			return err
		}
		args[i] = e.node[a]
	}
	if len(e.terms) >= e.lim.Terms {
		return overLimit("Terms")
	}
	e.node[t] = len(e.terms)
	e.terms = append(e.terms, t)
	e.args = append(e.args, args)
	e.heads = append(e.heads, headOf(t))
	if t.Sort().Kind() == logic.KindBool && t.Op() != logic.OpNot {
		return e.connect(t)
	}
	return nil
}

// connect gives a proposition its literal and the clauses of its structure.
func (e *engine) connect(t *logic.Term) error {
	e.vars++
	v := solver.Literal(e.vars)
	e.lits[t] = v
	if t.Op() != logic.OpAnd && t.Op() != logic.OpOr {
		return nil
	}
	sign := solver.Literal(1)
	if t.Op() == logic.OpOr {
		sign = -1 // not v is the conjunction of the negated operands
	}
	whole := []solver.Literal{sign * v}
	for _, a := range t.Args() {
		l := sign * e.literal(a)
		if err := e.clause([]solver.Literal{-sign * v, l}); err != nil {
			return err
		}
		whole = append(whole, -l)
	}
	return e.clause(whole)
}

// literal is the literal of a registered proposition.
func (e *engine) literal(t *logic.Term) solver.Literal {
	if t.Op() == logic.OpNot {
		return -e.lits[t.Args()[0]]
	}
	return e.lits[t]
}

// assert adds a proposition that is true in every model that matters.
func (e *engine) assert(t *logic.Term) error {
	if e.known[t] {
		return nil
	}
	if !e.b.Owns(t) {
		return fmt.Errorf("a lemma was built wrongly: %w", e.b.Err())
	}
	if err := e.register(t); err != nil {
		return err
	}
	e.known[t] = true
	switch t.Op() {
	case logic.OpAnd:
		for _, a := range t.Args() {
			if err := e.assert(a); err != nil {
				return err
			}
		}
		return nil
	case logic.OpOr:
		c := make([]solver.Literal, len(t.Args()))
		for i, a := range t.Args() {
			c[i] = e.literal(a)
		}
		return e.clause(c)
	}
	return e.clause([]solver.Literal{e.literal(t)})
}

func (e *engine) assertAll(ts ...*logic.Term) error {
	for _, t := range ts {
		if err := e.assert(t); err != nil {
			return err
		}
	}
	return nil
}

// truth is the value of a registered proposition in the candidate.
func (e *engine) truth(t *logic.Term) bool {
	v, _ := e.sat.Value(e.literal(t))
	return v
}

// refute runs both theories on the candidate and returns a clause that
// excludes it, or nil if both accept it.
func (e *engine) refute() ([]solver.Literal, error) {
	e.cc = newClosure(e.args, e.heads)
	e.memo, e.building = make(map[int]logic.Value), make(map[int]bool)
	yes, no := e.node[e.b.True()], e.node[e.b.False()]
	for i, t := range e.terms {
		if t.Sort().Kind() != logic.KindBool {
			continue
		}
		l, side := e.literal(t), yes
		if !e.truth(t) {
			l, side = -l, no
		}
		if i != side {
			e.cc.merge(i, side, l)
		}
		if t.Op() == logic.OpEq && side == yes {
			e.cc.merge(e.args[i][0], e.args[i][1], l)
		}
	}
	if e.cc.same(yes, no) {
		return e.exclude([]cause{{a: yes, b: no}}), nil
	}
	for i, t := range e.terms {
		if t.Op() == logic.OpEq && !e.truth(t) && e.cc.same(e.args[i][0], e.args[i][1]) {
			return e.exclude([]cause{{lit: -e.literal(t)}, {a: e.args[i][0], b: e.args[i][1]}}), nil
		}
	}
	return e.arithmetic()
}

// exclude negates the conjunction of the literals behind the reasons.
func (e *engine) exclude(why []cause) []solver.Literal {
	lits := make(map[solver.Literal]bool)
	for _, w := range why {
		if w.lit != 0 {
			lits[w.lit] = true
		} else {
			e.cc.explain(w.a, w.b, lits)
		}
	}
	c := make([]solver.Literal, 0, len(lits))
	for l := range lits {
		c = append(c, -l)
	}
	slices.Sort(c)
	return c
}

// linear adds f*t to a sum over simplex variables, and returns its constant.
func (e *engine) linear(sum map[int]*big.Rat, f *big.Rat, t *logic.Term) *big.Rat {
	switch t.Op() {
	case logic.OpNum:
		return new(big.Rat).Mul(f, t.Number())
	case logic.OpLin:
		k := new(big.Rat).Mul(f, t.Number())
		for i, a := range t.Args() {
			k.Add(k, e.linear(sum, new(big.Rat).Mul(f, t.Coefs()[i]), a))
		}
		return k
	case logic.OpToRat:
		return e.linear(sum, f, t.Args()[0])
	}
	v, ok := e.leaves[t]
	if !ok {
		v = e.sx.variable()
		e.leaves[t] = v
	}
	accumulate(sum, v, f)
	return new(big.Rat)
}

// arithmetic gives the simplex every comparison of the candidate and every
// equality of numbers found by the closure.
func (e *engine) arithmetic() ([]solver.Literal, error) {
	one, minus := big.NewRat(1, 1), big.NewRat(-1, 1)
	e.sx.reset()
	// atMost asserts sum + k <= 0, or sum + k < 0.
	atMost := func(sum map[int]*big.Rat, k *big.Rat, strict bool, why cause) []cause {
		if len(sum) == 0 {
			if k.Sign() < 0 || !strict && k.Sign() == 0 {
				return nil
			}
			return []cause{why}
		}
		v, f := e.sx.form(sum)
		at := amount{new(big.Rat).Quo(new(big.Rat).Neg(k), f), new(big.Rat)}
		if strict {
			at.d.SetInt64(int64(-f.Sign()))
		}
		return e.sx.limit(v, f.Sign() > 0, at, why)
	}
	for i, t := range e.terms {
		if t.Sort().Numeric() {
			e.linear(make(map[int]*big.Rat), one, t) // every leaf gets a value
			first := e.cc.root[i]
			if first == i {
				continue
			}
			for _, side := range [2]*big.Rat{one, minus} {
				sum := make(map[int]*big.Rat)
				k := e.linear(sum, side, t)
				k.Add(k, e.linear(sum, new(big.Rat).Neg(side), e.terms[first]))
				if c := atMost(sum, k, false, cause{a: i, b: first}); c != nil {
					return e.exclude(c), nil
				}
			}
			continue
		}
		if t.Op() != logic.OpLe && t.Op() != logic.OpLt {
			continue
		}
		sum := make(map[int]*big.Rat)
		x := t.Args()[0]
		var c []cause
		if e.truth(t) {
			k := e.linear(sum, one, x)
			c = atMost(sum, k, t.Op() == logic.OpLt, cause{lit: e.literal(t)})
		} else {
			k := e.linear(sum, minus, x)
			strict := t.Op() == logic.OpLe
			if strict && x.Sort().Kind() == logic.KindInt {
				strict = false
				k.Add(k, one)
			}
			c = atMost(sum, k, strict, cause{lit: -e.literal(t)})
		}
		if c != nil {
			return e.exclude(c), nil
		}
	}
	c, err := e.sx.check()
	if err != nil {
		return nil, err
	}
	if c != nil {
		return e.exclude(c), nil
	}
	e.vals = e.sx.values()
	return nil, nil
}

// number is the value of a numeric term in the candidate. A leaf which the
// simplex has not met is 0.
func (e *engine) number(t *logic.Term) *big.Rat {
	switch t.Op() {
	case logic.OpNum:
		return t.Number()
	case logic.OpLin:
		sum := new(big.Rat).Set(t.Number())
		for i, a := range t.Args() {
			sum.Add(sum, new(big.Rat).Mul(t.Coefs()[i], e.number(a)))
		}
		return sum
	case logic.OpToRat:
		return e.number(t.Args()[0])
	}
	if v, ok := e.leaves[t]; ok && v < len(e.vals) {
		return e.vals[v]
	}
	return new(big.Rat)
}

// branch splits on an integer leaf whose value is not an integer.
func (e *engine) branch() error {
	for _, t := range e.terms {
		if _, leaf := e.leaves[t]; !leaf || t.Sort().Kind() != logic.KindInt {
			continue
		}
		if x := e.number(t); !x.IsInt() {
			floor := new(big.Int).Div(x.Num(), x.Denom())
			return e.register(e.b.Le(t, e.b.BigInt(floor)))
		}
	}
	return nil
}

// agree makes the candidate decide equalities on which functions depend: two
// applications whose arguments have equal values, but which the closure does
// not know to be equal.
func (e *engine) agree() error {
	first := make(map[string]int)
	for i, n := 0, len(e.cc.root); i < n; i++ {
		if !observes(e.terms[i]) {
			continue
		}
		key := e.heads[i]
		for _, a := range e.args[i] {
			v, err := e.value(e.terms[a])
			if err != nil {
				return err
			}
			key += "," + strconv.Quote(v.Key())
		}
		j, seen := first[key]
		if !seen {
			first[key] = i
			continue
		}
		if e.cc.same(i, j) {
			continue
		}
		for k, a := range e.args[i] {
			if c := e.args[j][k]; !e.cc.same(a, c) {
				if err := e.register(e.b.Eq(e.terms[a], e.terms[c])); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// confirm builds a model from the candidate and replays it. If the model fails at
// a value of a quantifier that the candidate has as true, it adds that instance and
// asks for another candidate.
func (e *engine) confirm(q Query) (m *logic.Model, again bool, err error) {
	if m, err = e.model(); err != nil {
		return nil, false, err
	}
	if err := logic.Replay(q.Assume, q.Prove, m); err != nil {
		if again, failed := e.correct(m); failed != nil || again {
			return nil, again, failed
		}
		return nil, false, &stop{CauseIncomplete, "no lemma is left and the candidate model was not confirmed: " + err.Error() + e.idle()}
	}
	return m, false, nil
}
