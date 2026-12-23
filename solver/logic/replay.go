package logic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

const (
	defaultElements = 100_000
	maxReplaySteps  = 4_000_000
)

// Model is a complete interpretation: any function argument or unspecified
// access without an entry takes the Default value of its sort.
type Model struct {
	Consts map[string]Value
	// Funcs maps a function name and ArgKey of its arguments to a result.
	Funcs map[string]map[string]Value
	// Partial maps AccessKey to the value of an unspecified access.
	Partial map[string]Value
	// Elements limits the size of any collection built during replay. Zero
	// means a built-in limit.
	Elements int
	// Unspecified lists the unspecified accesses met by the last Replay.
	Unspecified []string

	witness map[*Term][]Value
}

// NewModel returns a model without entries.
func NewModel() *Model {
	return &Model{
		Consts:  make(map[string]Value),
		Funcs:   make(map[string]map[string]Value),
		Partial: make(map[string]Value),
		witness: make(map[*Term][]Value),
	}
}

// ArgKey is the Funcs key for a list of arguments.
func ArgKey(args ...Value) string { return strings.Join(keysOf(args), ";") }

// AccessKey is the Partial key for a SeqAt, Get, DictGet, Field or division
// term when its operands have these values.
func AccessKey(t *Term, args ...Value) string {
	name := map[Op]string{OpSeqAt: "at", OpGet: "get", OpDictGet: "entry",
		OpTruncDiv: "div", OpTruncMod: "mod", OpRatDiv: "ratdiv", OpField: "field " + t.name, OpRank: "rank"}[t.op]
	return name + " " + args[0].sort.text + " " + ArgKey(args...)
}

// SetWitness records values which falsify the body of a closed quantifier.
// Replay checks them; a wrong witness proves nothing.
func (m *Model) SetWitness(q *Term, values []Value) {
	if m.witness == nil {
		m.witness = make(map[*Term][]Value)
	}
	m.witness[q] = values
}

// Eval evaluates a closed term.
func (m *Model) Eval(t *Term) (Value, error) {
	if t == nil || t.op == OpInvalid || !t.Closed() {
		return Value{}, errors.New("only a valid closed term has a value")
	}
	return m.evaluator().eval(t)
}

// Failing returns values for the variables of a closed quantifier at which its
// body is false in m, and none if it is true. An error means that m does not tell.
func (m *Model) Failing(q *Term) ([]Value, error) {
	if q == nil || q.op != OpForall || !q.Closed() {
		return nil, errors.New("only a closed quantifier can fail at a value")
	}
	e := m.evaluator()
	if _, err := e.eval(q); err != nil {
		return nil, err
	}
	return e.failing[q], nil
}

// Replay returns nil exactly when every assumption is true and prove is false
// in m. An error wrapping ErrUndecided means that it could not tell.
func Replay(assume []*Term, prove *Term, m *Model) error {
	if m == nil {
		return errors.New("no model")
	}
	e := m.evaluator()
	check := func(t *Term, want bool) error {
		if t == nil || t.op == OpInvalid || !t.Closed() || t.sort.kind != KindBool {
			return errors.New("the query is not made of closed propositions")
		}
		v, err := e.eval(t)
		if err != nil {
			return err
		}
		if v.truth != want {
			return fmt.Errorf("%s is %t in the model", t, v.truth)
		}
		return nil
	}
	for _, t := range assume {
		if err := check(t, true); err != nil {
			return err
		}
	}
	if err := check(prove, false); err != nil {
		return err
	}
	m.Unspecified = e.unspecified
	return nil
}

type evaluator struct {
	m           *Model
	env         map[*Term]Value
	memo        map[*Term]Value
	left        int
	elements    int
	unspecified []string
	noted       map[string]bool
	failing     map[*Term][]Value // where the body of a quantifier was false
}

func (m *Model) evaluator() *evaluator {
	n := m.Elements
	if n <= 0 {
		n = defaultElements
	}
	return &evaluator{m: m, env: make(map[*Term]Value), memo: make(map[*Term]Value), left: maxReplaySteps, elements: n, noted: make(map[string]bool), failing: make(map[*Term][]Value)}
}

func (e *evaluator) eval(t *Term) (Value, error) {
	if e.left--; e.left < 0 {
		return Value{}, fmt.Errorf("too many steps: %w", ErrUndecided)
	}
	if !t.Closed() {
		return e.compute(t)
	}
	if v, ok := e.memo[t]; ok {
		return v, nil
	}
	v, err := e.compute(t)
	if err == nil {
		e.memo[t] = v
	}
	return v, err
}

func (e *evaluator) compute(t *Term) (Value, error) {
	switch t.op {
	case OpTrue, OpFalse:
		return BoolValue(t.op == OpTrue), nil
	case OpConst:
		if v, ok := e.m.Consts[t.name]; ok && v.sort.Equal(t.sort) {
			return v, nil
		}
		return Value{}, fmt.Errorf("the model gives %s no value of sort %s", t.name, t.sort)
	case OpVar:
		if v, ok := e.env[t]; ok {
			return v, nil
		}
		return Value{}, fmt.Errorf("variable %s is not bound here: %w", t.name, ErrUndecided)
	case OpAnd, OpOr:
		// One decisive operand settles the result even if another cannot be
		// evaluated.
		var failed error
		for _, a := range t.args {
			v, err := e.eval(a)
			if err != nil {
				failed = err
			} else if v.truth == (t.op == OpOr) {
				return v, nil
			}
		}
		return BoolValue(t.op == OpAnd), failed
	case OpIte:
		c, err := e.eval(t.args[0])
		if err != nil {
			return Value{}, err
		}
		if c.truth {
			return e.eval(t.args[1])
		}
		return e.eval(t.args[2])
	case OpForall:
		return e.forall(t)
	}
	xs := make([]Value, len(t.args))
	for i, a := range t.args {
		v, err := e.eval(a)
		if err != nil {
			return Value{}, err
		}
		xs[i] = v
	}
	return e.apply(t, xs)
}

func (e *evaluator) apply(t *Term, xs []Value) (Value, error) {
	switch t.op {
	case OpNot:
		return BoolValue(!xs[0].truth), nil
	case OpEq:
		return BoolValue(xs[0].key == xs[1].key), nil
	case OpNum:
		return NumberValue(t.sort, t.num)
	case OpLin:
		sum := new(big.Rat).Set(t.num)
		for i, x := range xs {
			sum.Add(sum, new(big.Rat).Mul(t.coef[i], x.num))
		}
		return NumberValue(t.sort, sum)
	case OpMul:
		p := big.NewRat(1, 1)
		for _, x := range xs {
			p.Mul(p, x.num)
		}
		return NumberValue(t.sort, p)
	case OpTruncDiv, OpTruncMod, OpRatDiv:
		x, y := xs[0].num, xs[1].num
		if y.Sign() == 0 {
			return e.partial(t, xs)
		}
		if t.op == OpRatDiv {
			return NumberValue(t.sort, new(big.Rat).Quo(x, y))
		}
		q, r := new(big.Int).QuoRem(x.Num(), y.Num(), new(big.Int))
		if t.op == OpTruncDiv {
			return intValue(q), nil
		}
		return intValue(r), nil
	case OpToRat:
		return NumberValue(ratSort, xs[0].num)
	case OpLe:
		return BoolValue(xs[0].num.Sign() <= 0), nil
	case OpLt:
		return BoolValue(xs[0].num.Sign() < 0), nil
	case OpApp:
		if v, ok := e.m.Funcs[t.name][ArgKey(xs...)]; ok {
			if !v.sort.Equal(t.sort) {
				return Value{}, fmt.Errorf("the model gives %s a result of the wrong sort", t.name)
			}
			return v, nil
		}
		return Default(t.sort), nil
	}
	if t.op <= OpSeqToBag && t.op >= OpSeqLit {
		return e.collection(t, xs)
	}
	if t.op >= OpData {
		return e.data(t, xs)
	}
	return e.mapping(t, xs)
}

func (e *evaluator) partial(t *Term, xs []Value) (Value, error) {
	k := AccessKey(t, xs...)
	if !e.noted[k] {
		e.noted[k] = true
		e.unspecified = append(e.unspecified, k)
	}
	if v, ok := e.m.Partial[k]; ok {
		if !v.sort.Equal(t.sort) {
			return Value{}, fmt.Errorf("the model gives %s a value of the wrong sort", k)
		}
		return v, nil
	}
	return Default(t.sort), nil
}

// forall evaluates over the whole domain when it is Bool, or a range of
// integers outside which the body is true. Otherwise only a recorded witness
// can settle it, as false.
func (e *evaluator) forall(q *Term) (Value, error) {
	var refuted, undecided error
	refuted = errors.New("refuted")
	try := func(v Value) error {
		if v.truth {
			return nil
		}
		return refuted
	}
	if w, ok := e.m.witness[q]; ok && len(w) == len(q.vars) {
		saved := e.env
		e.env = make(map[*Term]Value, len(w))
		good := true
		for i, x := range q.vars {
			good = good && w[i].sort.Equal(x.sort)
			e.env[x] = w[i]
		}
		v, err := e.eval(q.args[0])
		e.env = saved
		if good && err == nil && !v.truth {
			return BoolValue(false), nil
		}
	}
	// Without values for its variables, a body has a value only if that does not
	// depend on them, such as a disjunction with a part that is true anyway.
	saved := e.env
	e.env = make(map[*Term]Value, len(saved))
	for v, x := range saved {
		if !contains(q.vars, v) {
			e.env[v] = x
		}
	}
	fixed, err := e.eval(q.args[0])
	e.env = saved
	if err == nil {
		if !fixed.truth {
			e.failing[q] = make([]Value, len(q.vars))
			for i, x := range q.vars {
				e.failing[q][i] = Default(x.sort)
			}
		}
		return fixed, nil
	}
	guards := rangeGuards(q.args[0])
	var walk func(rest []*Term) error
	walk = func(rest []*Term) error {
		if len(rest) == 0 {
			v, err := e.eval(q.args[0])
			if err != nil {
				return err
			}
			if !v.truth {
				at := make([]Value, len(q.vars))
				for i, x := range q.vars {
					at[i] = e.env[x]
				}
				e.failing[q] = at
			}
			return try(v)
		}
		for i, x := range rest {
			dom, err := e.domain(x, rest, guards)
			if err != nil {
				undecided = err
				continue
			}
			others := append(append([]*Term(nil), rest[:i]...), rest[i+1:]...)
			saved, had := e.env[x]
			var failed error
			for _, v := range dom {
				e.env[x] = v
				if err := walk(others); errors.Is(err, refuted) {
					failed = err
					break
				} else if err != nil {
					failed = err
				}
			}
			delete(e.env, x)
			if had {
				e.env[x] = saved
			}
			return failed
		}
		return undecided
	}
	switch err := walk(q.vars); {
	case err == nil:
		return BoolValue(true), nil
	case errors.Is(err, refuted):
		return BoolValue(false), nil
	default:
		return Value{}, err
	}
}

// rangeGuards lists comparisons s <= 0 or s < 0 such that the body is true
// whenever one of them is false. Each is a sum and is read as s <= 0, which is
// weaker and so only widens the range.
func rangeGuards(body *Term) []linear {
	parts := []*Term{body}
	if body.op == OpOr {
		parts = body.args
	}
	var out []linear
	need := func(t *Term) { // the body is true unless t is
		negative := t.op == OpNot
		if negative {
			t = t.args[0]
		}
		if t.op != OpLe || t.args[0].sort.kind != KindInt {
			return
		}
		l := newLinear()
		if negative { // not (s <= 0) is 1 - s <= 0
			l.add(big.NewRat(-1, 1), t.args[0])
			l.k.Add(l.k, big.NewRat(1, 1))
		} else {
			l.add(big.NewRat(1, 1), t.args[0])
		}
		out = append(out, l)
	}
	for _, p := range parts {
		switch {
		case p.op == OpNot && p.args[0].op == OpAnd:
			for _, g := range p.args[0].args {
				need(g)
			}
		case p.op == OpNot:
			need(p.args[0])
		case p.op == OpLe:
			need(p.owner.Not(p))
		}
	}
	return out
}

// domain lists the values of x which matter, given the variables already
// bound; pending are those which are not.
func (e *evaluator) domain(x *Term, pending []*Term, guards []linear) ([]Value, error) {
	if x.sort.kind == KindBool {
		return []Value{BoolValue(false), BoolValue(true)}, nil
	}
	fail := fmt.Errorf("%s ranges over all of %s: %w", x.name, x.sort, ErrUndecided)
	if x.sort.kind != KindInt {
		return nil, fail
	}
	var lo, hi *big.Int
	for _, g := range guards {
		c := g.coef[x]
		if c == nil || c.Sign() == 0 {
			continue
		}
		rest, usable := new(big.Rat).Set(g.k), true
		for t, f := range g.coef {
			if t == x || f.Sign() == 0 {
				continue
			}
			for _, p := range pending {
				usable = usable && !contains(t.free, p)
			}
			if !usable {
				break
			}
			v, err := e.eval(t)
			if err != nil {
				usable = false
				break
			}
			rest.Add(rest, new(big.Rat).Mul(f, v.num))
		}
		if !usable {
			continue
		}
		// c*x + rest <= 0 bounds x by -rest/c.
		limit := rest.Quo(rest.Neg(rest), c)
		if c.Sign() > 0 {
			if n := floor(limit); hi == nil || n.Cmp(hi) < 0 {
				hi = n
			}
		} else {
			n := floor(new(big.Rat).Neg(limit))
			if n.Neg(n); lo == nil || n.Cmp(lo) > 0 {
				lo = n
			}
		}
	}
	if lo == nil || hi == nil {
		return nil, fail
	}
	return e.integers(lo, new(big.Int).Add(hi, big.NewInt(1)))
}

func contains(ts []*Term, x *Term) bool {
	for _, t := range ts {
		if t == x {
			return true
		}
	}
	return false
}

// integers lists lo, lo+1, ..., hi-1.
func (e *evaluator) integers(lo, hi *big.Int) ([]Value, error) {
	n := new(big.Int).Sub(hi, lo)
	if n.Sign() <= 0 {
		return nil, nil
	}
	if !n.IsInt64() || n.Int64() > int64(e.elements) {
		return nil, fmt.Errorf("a range of %s integers: %w", n, ErrUndecided)
	}
	out := make([]Value, n.Int64())
	for i := range out {
		out[i] = intValue(new(big.Int).Add(lo, big.NewInt(int64(i))))
	}
	return out, nil
}
