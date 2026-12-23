package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"math/big"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Predicate instances: fold, unfold, unfolding, and instances in assertions.
// docs/parity-lanes/abstraction/SEMANTICS.md states the rules.
//
// The body of a predicate is taken conjunct by conjunct. Under a condition, as
// in x != nil ==> acc(x), an amount is Ite(condition, amount, 0) and a fact is
// an implication, so a body never splits the path.

// absPredicate is a declared predicate. The receiver, if any, is the first
// parameter; a parameter without a name is nil. body is nil if it is abstract.
type absPredicate struct {
	name   string       // distinct for each declaration
	params []*ast.Ident // renamed after the checks, so read by names only
	body   ast.Expr
}

// names are the parameters as variables of the executor.
func (p *absPredicate) names() []string {
	out := make([]string, len(p.params))
	for i, id := range p.params {
		if id != nil {
			out[i] = id.Name
		}
	}
	return out
}

// absCall is what the checker resolved a call of a predicate to.
type absCall struct {
	pred *absPredicate
	args []ast.Expr // the receiver first
}

// absCells is what this lane needs from the heap lane. e is always evaluated in
// read, and permission moves in s. An amount may depend on conditions: where it
// is 0, nothing is required, not even that the location is not nil.
type absCells interface {
	// inhale gains amount of each cell of e. value gives a cell's content; cell
	// tells the cells of one e apart, and depends only on the type of e.
	inhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, value func(cell string, sort *logic.Sort) *logic.Term) jumpState
	// exhale gives up amount of each cell of e, and reports each content to
	// keep. With small the amount is a wildcard's: the obligation is that
	// something is held, and then that amount is less than what is held. A
	// failure is reported as failure(site, "permission_error").
	exhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, small bool, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool)
	// held is the condition that s holds amount of each cell of e. It moves
	// nothing; assume needs it.
	held(r *jumpRun, e ast.Expr, s jumpState, amount *logic.Term) *logic.Term
}

// absRun is the executor with what this lane adds to it.
type absRun struct {
	*jumpRun
	cells absCells // nil refuses acc of a location
	// resolve is what the checker found a call of a predicate to mean.
	resolve func(*ast.CallExpr) (absCall, bool)
}

type absInstance struct {
	pred   *absPredicate
	values []any // sliceInt, sliceBool or jumpValue
	args   []*logic.Term
}

func (a *absRun) learn(s jumpState, facts ...*logic.Term) jumpState {
	for _, f := range facts {
		if f != a.logic().True() {
			s = s.knowing(termBool(f))
		}
	}
	return s
}

// callOf is the resolved predicate call that e is, if it is one.
func (a *absRun) callOf(e ast.Expr) (absCall, bool) {
	call, ok := feUnparen(e).(*ast.CallExpr)
	if !ok {
		return absCall{}, false
	}
	return a.resolve(call)
}

// access splits acc(e, p) and acc(e) into e and p. Any other e is itself.
func (a *absRun) access(e ast.Expr) (target, amount ast.Expr) {
	e = feUnparen(e)
	if x, ok := e.(*feForm); ok && x.Op == "acc" {
		if len(x.Args) == 2 {
			return feUnparen(x.Args[0]), x.Args[1]
		}
		return feUnparen(x.Args[0]), nil
	}
	return e, nil
}

// instance evaluates the arguments of a predicate call. Arguments are values.
func (a *absRun) instance(e ast.Expr, s jumpState) (absInstance, bool) {
	c, ok := a.callOf(e)
	if !ok || len(c.args) != len(c.pred.params) {
		a.stop(a.fail(e.Pos(), "unsupported predicate instance"))
		return absInstance{}, false
	}
	out := absInstance{pred: c.pred}
	for n, x := range c.args {
		v := a.value(x, s)
		if n == 0 {
			if out.pred, v, ok = a.unbox(c.pred, v); !ok {
				a.stop(a.fail(e.Pos(), "%s has no counterpart on the type", c.pred.name))
				return absInstance{}, false
			}
		}
		t := a.termOf(v)
		if t == nil {
			a.stop(a.fail(x.Pos(), "unsupported predicate argument"))
			return absInstance{}, false
		}
		out.values, out.args = append(out.values, v), append(out.args, t)
	}
	return out, a.err == nil
}

// scope is s with the parameters of the instance as its only variables.
func (i absInstance) scope(s jumpState) jumpState {
	return absBind(s, i.pred.names(), i.values)
}

// after is s with what was learned and moved in body.
func (s jumpState) after(body jumpState) jumpState {
	s.facts, s.stores = body.facts, body.stores
	return s
}

// amount reads the amount of a statement or an assertion; nil is 1. It must be
// a constant or `_`, for which it is a fresh positive number and small.
func (a *absRun) amount(e ast.Expr, read, s jumpState) (t *logic.Term, small bool, out jumpState) {
	b := a.logic()
	if e == nil {
		return b.Rat(big.NewRat(1, 1)), false, s
	}
	if id, ok := feUnparen(e).(*ast.Ident); ok && id.Name == "_" {
		small = true
	}
	if small {
		t = b.Fresh("wildcard", logic.RatSort())
		return t, true, a.learn(s, b.Lt(absZero(b), t))
	}
	n := absFraction(a.jumpRun, e)
	if n == nil || n.Sign() < 0 {
		a.stop(a.fail(e.Pos(), "only constant permission amounts are supported with predicates"))
		return absZero(b), false, s
	}
	return b.Rat(n), false, s
}

// absNoDivision reports whether e is a sum or product of literals and names. Any
// other node counts as a division.
func absNoDivision(e ast.Expr) bool {
	switch x := feUnparen(e).(type) {
	case *ast.BasicLit, *ast.Ident:
		return true
	case *ast.UnaryExpr:
		return absNoDivision(x.X)
	case *ast.BinaryExpr:
		return (x.Op == token.ADD || x.Op == token.SUB || x.Op == token.MUL) && absNoDivision(x.X) && absNoDivision(x.Y)
	}
	return false
}

// absFraction is a constant permission amount, or nil. Where an amount stands,
// the division of two integers is a fraction; as an integer 1/2 would be 0, and an
// access would ask for nothing. A division anywhere else is not read.
func absFraction(r *jumpRun, e ast.Expr) *big.Rat {
	whole := func(e ast.Expr) *big.Rat {
		n := feConstOf(r, e)
		if n == nil || !absNoDivision(e) {
			return nil
		}
		return new(big.Rat).SetInt(n)
	}
	switch x := feUnparen(e).(type) {
	case *feForm:
		switch x.Op {
		case "writePerm":
			return big.NewRat(1, 1)
		case "noPerm":
			return new(big.Rat)
		}
		return nil
	case *ast.BinaryExpr:
		if x.Op == token.QUO {
			p, q := whole(x.X), whole(x.Y)
			if p == nil || q == nil || q.Sign() <= 0 {
				return nil
			}
			return p.Quo(p, q)
		}
		return whole(x)
	case *ast.BasicLit, *ast.Ident:
		return whole(x)
	}
	return nil
}

// takeInstance gives up amount of an instance. held is the condition that was
// checked. The amount may be 0 under some conditions.
func (a *absRun) takeInstance(i absInstance, s jumpState, amount *logic.Term, small bool, site string, at token.Position) (out jumpState, snap *logic.Term, held sliceBool, ok bool) {
	b, store := a.logic(), absStoreOf(s)
	sum, wanted := store.held(b, i.pred.name, i.args), b.Lt(absZero(b), amount)
	goal := b.Le(amount, sum)
	if small {
		goal = b.Implies(wanted, b.Lt(absZero(b), sum))
	}
	held = termBool(goal)
	s, ok = a.check(s, held, failure(site, "permission_error"), at)
	if small {
		s = a.learn(s, b.Implies(wanted, b.Lt(amount, sum)))
	}
	snap, facts := store.snapshot(b, i.pred.name, i.args)
	s = a.learn(s, facts...)
	return store.take(b, i.pred.name, i.args, amount).in(s), snap, held, ok
}

func (a *absRun) giveInstance(i absInstance, s jumpState, amount, snap *logic.Term) jumpState {
	store, facts := absStoreOf(s).gain(a.logic(), absChunk{pred: i.pred.name, args: i.args, amount: amount, snap: snap})
	return a.learn(store.in(s), facts...)
}

// absWalk moves the body of one instance into the state, or out of it.
type absWalk struct {
	*absRun
	pred   string
	snap   *logic.Term
	scale  *logic.Term // the amount of the instance, positive
	small  bool        // scale is a wildcard's
	place  int         // next access of the body, in source order
	out    bool
	before jumpState // with out, where values are read: the state before the exhale
	goes   string    // with out, the error that a failure is
	at     token.Position
}

// slot is the value at one access of the body, as a function of the snap. The
// value of an access that is not made is left open.
func (w *absWalk) slot(place int, cell string, sort *logic.Sort) *logic.Term {
	b := w.logic()
	return b.Apply(b.Func(fmt.Sprintf("%s/%d/%s", w.pred, place, cell), []*logic.Sort{absSnapshot}, sort), w.snap)
}

// kept states that the value at an access of the body is value, if any of it
// goes into the instance.
func (w *absWalk) kept(place int, cell string, amount, value *logic.Term) *logic.Term {
	b := w.logic()
	return b.Implies(b.Lt(absZero(b), amount), b.Eq(w.slot(place, cell, value.Sort()), value))
}

// visit walks e. A node that the walk does not know may hide a permission, so it
// ends the run.
func (a *absRun) visit(e ast.Expr, f func(ast.Node) bool) {
	l, ok := a.lowering.(feLowered)
	if !ok {
		a.stop(a.fail(e.Pos(), "a predicate outside the shared checker"))
		return
	}
	if u := l.c.f.feWalk(e, f); u != nil {
		a.stop(a.fail(u.Pos(), "this construct in a predicate"))
	}
}

// resources reports whether e has an access or an instance as an assertion.
// What is inside unfolding is a value.
func (a *absRun) resources(e ast.Expr) bool {
	found := false
	a.visit(e, func(n ast.Node) bool {
		switch x := n.(type) {
		case *feForm:
			if x.Op == "unfolding" {
				return false
			}
			found = found || x.Op == "acc"
		case *ast.CallExpr:
			_, instance := a.resolve(x)
			found = found || instance
		}
		return !found
	})
	return found
}

// walk takes e, which holds under guard, conjunct by conjunct.
func (w *absWalk) walk(e ast.Expr, s jumpState, guard sliceBool) (jumpState, bool) {
	if w.err != nil {
		return s, false
	}
	e = feUnparen(e)
	read := s
	if w.out {
		read = w.before
		read.facts = s.facts
	}
	if guard.op != "true" {
		read = read.knowing(guard)
	}
	if !w.resources(e) {
		holds := sliceImplies(guard, w.bool(e, read))
		if w.out {
			return w.check(s, holds, failure(w.goes, "assertion_error"), w.at)
		}
		return s.knowing(holds), w.err == nil
	}
	switch x := e.(type) {
	case *ast.BinaryExpr:
		if x.Op == token.LAND {
			s, ok := w.walk(x.X, s, guard)
			if !ok {
				return s, false
			}
			return w.walk(x.Y, s, guard)
		}
	case *feForm:
		switch {
		case x.Op == "==>" && len(x.Args) == 2 && !w.resources(x.Args[0]):
			return w.walk(x.Args[1], s, sliceAll(guard, w.bool(x.Args[0], read)))
		case x.Op == "?:" && len(x.Args) == 3 && !w.resources(x.Args[0]):
			c := w.bool(x.Args[0], read)
			s, ok := w.walk(x.Args[1], s, sliceAll(guard, c))
			if !ok {
				return s, false
			}
			return w.walk(x.Args[2], s, sliceAll(guard, sliceNot(c)))
		case x.Op == "acc":
			return w.move(x, read, s, guard)
		}
	case *ast.CallExpr:
		return w.move(x, read, s, guard)
	}
	w.stop(w.fail(e.Pos(), "unsupported assertion in a predicate body"))
	return s, false
}

// move takes one access or instance of the body.
func (w *absWalk) move(e ast.Expr, read, s jumpState, guard sliceBool) (jumpState, bool) {
	b := w.logic()
	place := w.place
	w.place++
	target, written := w.access(e)
	amount, small, s := w.amount(written, read, s)
	if w.err != nil {
		return s, false
	}
	if !small {
		amount, small = b.Scale(absKnown(amount), w.scale), w.small
	}
	amount = b.Ite(w.boolTerm(guard), amount, absZero(b))

	if _, ok := w.callOf(target); ok {
		i, ok := w.instance(target, read)
		if !ok {
			return s, false
		}
		if !w.out {
			return w.giveInstance(i, s, amount, w.slot(place, "", absSnapshot)), true
		}
		s, snap, _, ok := w.takeInstance(i, s, amount, small, w.goes, w.at)
		return w.learn(s, w.kept(place, "", amount, snap)), ok
	}
	if w.cells == nil {
		w.stop(w.fail(target.Pos(), "acc of a location is unsupported in a predicate body"))
		return s, false
	}
	if !w.out {
		s = w.cells.inhale(w.jumpRun, target, read, s, amount, func(cell string, sort *logic.Sort) *logic.Term {
			return w.slot(place, cell, sort)
		})
		return s, w.err == nil
	}
	var facts []*logic.Term
	s, ok := w.cells.exhale(w.jumpRun, target, read, s, amount, small, w.goes, w.at, func(cell string, value *logic.Term) {
		facts = append(facts, w.kept(place, cell, amount, value))
	})
	return w.learn(s, facts...), ok && w.err == nil
}

// opened evaluates the instance and the amount of a fold or an unfold. An
// amount of 0 is refused: whether the body's facts then hold is up to Viper.
func (a *absRun) opened(e ast.Expr, s jumpState) (i absInstance, amount *logic.Term, small bool, out jumpState, ok bool) {
	target, written := a.access(e)
	if i, ok = a.instance(target, s); !ok {
		return i, nil, false, s, false
	}
	if i.pred.body == nil {
		a.stop(a.fail(e.Pos(), "%s has no body", i.pred.name))
		return i, nil, false, s, false
	}
	a.relies(i.pred)
	amount, small, s = a.amount(written, s, s)
	if a.err == nil && !small && !absPositive(amount) {
		a.stop(a.fail(e.Pos(), "a predicate is folded or unfolded by a positive amount only"))
	}
	return i, amount, small, s, a.err == nil
}

// fold gives up the body and gains the instance.
func (a *absRun) fold(e ast.Expr, s jumpState, at token.Position) (jumpState, bool) {
	a.site = "fold_error"
	i, amount, small, s, ok := a.opened(e, s)
	if !ok {
		return s, false
	}
	body := i.scope(s)
	w := &absWalk{absRun: a, pred: i.pred.name, snap: a.logic().Fresh("snapshot", absSnapshot), scale: amount, small: small,
		out: true, before: body, goes: "fold_error", at: at}
	if body, ok = w.walk(i.pred.body, body, sliceTrue); !ok {
		return s, false
	}
	return a.giveInstance(i, s.after(body), amount, w.snap), true
}

// unfold gives up the instance and gains the body. held is what was checked;
// it is false in the state if ok is false.
func (a *absRun) unfold(e ast.Expr, s jumpState, site string, at token.Position) (out jumpState, held sliceBool, ok bool) {
	i, amount, small, s, ok := a.opened(e, s)
	if !ok {
		return s, sliceFalse, false
	}
	s, snap, held, ok := a.takeInstance(i, s, amount, small, site, at)
	w := &absWalk{absRun: a, pred: i.pred.name, snap: snap, scale: amount}
	body, walked := w.walk(i.pred.body, i.scope(s), sliceTrue)
	return s.after(body), held, ok && walked
}

// unfolding is the value of e while the instance is unfolded. What the body
// says is known of the value only, and only if the instance is held: a query
// that mentions the value may be about a path on which it is not.
func (a *absRun) unfolding(instance, e ast.Expr, s jumpState, at token.Position) any {
	if a.site == "" {
		a.stop(unsupported(at, "unfolding in a place without a known error"))
		return sliceFalse
	}
	open, held, _ := a.unfold(instance, s, a.site, at)
	v := a.value(e, open)
	x := a.terms.fresh("unfolding")
	var is, out = sliceFalse, any(x)
	switch v := v.(type) {
	case sliceInt:
		is = sliceRel("eq", x, v)
	case sliceBool:
		yes := sliceRel("eq", x, sliceNum(1))
		is = sliceAll(sliceImplies(yes, v), sliceImplies(v, yes))
		out = yes
	default:
		a.stop(a.fail(e.Pos(), "unfolding gives an integer or a condition only"))
	}
	if a.err == nil {
		known := append([]sliceBool{is}, open.facts[len(s.facts):]...)
		a.meaning[x.names()[0]] = sliceImplies(held, sliceAll(known...))
	}
	return out
}

// inhaleInstance adds P(e) or acc(P(e), p) to the state. Nothing is known about
// the values in it.
func (a *absRun) inhaleInstance(e ast.Expr, s jumpState) jumpState {
	target, written := a.access(e)
	i, ok := a.instance(target, s)
	if !ok {
		return s
	}
	amount, _, s := a.amount(written, s, s)
	return a.giveInstance(i, s, amount, a.logic().Fresh("snapshot", absSnapshot))
}

// exhaleInstance takes P(e) or acc(P(e), p) out of the state. e is evaluated in
// read, the state before the whole assertion.
func (a *absRun) exhaleInstance(e ast.Expr, read, s jumpState, site string, at token.Position) (jumpState, bool) {
	target, written := a.access(e)
	i, ok := a.instance(target, read)
	if !ok {
		return s, false
	}
	amount, small, s := a.amount(written, read, s)
	if a.err != nil {
		return s, false
	}
	s, _, _, ok = a.takeInstance(i, s, amount, small, site, at)
	return s, ok
}

// formed names the Function that checks the body of p with wellFormed. No source
// can use the name.
func (p *absPredicate) formed() string { return "(predicate " + p.name + ")" }

// relies records that p is opened here, so that this is proved only if the body of
// p is well-formed. What that body uses is in the Dependencies of its own check.
func (a *absRun) relies(p *absPredicate) {
	if a.deps == nil {
		a.stop(fmt.Errorf("native front: %s is opened where dependencies are not recorded", p.name))
		return
	}
	a.deps[p.formed()] = true
}

// uses records all that a predicate body names and that has a check: functions it
// calls and predicates it opens, also where the evaluation does not get to them. If
// one of them opens this predicate again, that is a cycle, which is not proved.
func (a *absRun) uses(body ast.Expr) {
	l, ok := a.lowering.(feLowered)
	if !ok {
		a.stop(a.fail(body.Pos(), "a predicate outside the shared checker"))
		return
	}
	a.visit(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CallExpr:
			if f := l.c.callee(x); f != nil {
				a.deps[l.c.functionName(f.fn)] = true
			}
		case *feForm:
			if x.Op != "unfolding" || len(x.Args) == 0 {
				break
			}
			target, _ := a.access(x.Args[0])
			if c, ok := a.callOf(target); ok {
				a.relies(c.pred)
			} else {
				a.stop(a.fail(x.Pos(), "unfolding of something that is not a declared predicate, in a predicate"))
			}
		}
		return true
	})
}

// wellFormed checks the body of a predicate on its own: from an empty store, each
// read must be allowed by what stands before it. s gives the parameters arbitrary
// values. Whatever opens the predicate relies on this check. a must be a new run:
// its deps are what the check depends on.
func (a *absRun) wellFormed(p *absPredicate, s jumpState) {
	if len(a.deps) != 0 || a.deps == nil {
		a.stop(fmt.Errorf("native front: the check of %s needs a run of its own", p.name))
		return
	}
	a.uses(p.body)
	w := &absWalk{absRun: a, pred: p.name, snap: a.logic().Fresh("snapshot", absSnapshot), scale: a.logic().Rat(big.NewRat(1, 1))}
	a.site = "predicate_not_well_defined"
	w.walk(p.body, s, sliceTrue)
}
