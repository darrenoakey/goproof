package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// assume, inhale, exhale, refute, assert by, asserting, and old at a label.
// docs/parity-lanes/abstraction/STATE.md states the rules.

func init() {
	// The core types the statements and old: its rules for them are the same.
	feAddTyping("abstraction", feTyping{
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"form:asserting": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
				x := e.(*feForm)
				c.assertion(x.Args[0])
				if !c.pure(x.Args[1], true) {
					c.report(x.Args[1].Pos(), "expected a pure expression without permissions")
				}
				return c.typeOf(x.Args[1])
			},
		},
	})

	run := func(f func(a *absRun, x *feStmt, s jumpState) (jumpState, bool)) func(*jumpRun, ast.Stmt, jumpState, func(jumpState)) {
		return func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
			if out, ok := f(absOf(r), st.(*feStmt), s); ok && r.err == nil {
				next(out)
			}
		}
	}
	nothing := func(*feCheck, ast.Stmt) ([]string, bool) { return nil, true }
	feAddLowering("abstraction", feLowering{
		Entry: func(_ *jumpRun, s jumpState) jumpState { return absLabels{}.in(s) },
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"form:asserting": func(r *jumpRun, e ast.Expr, s jumpState) any { return absOf(r).asserting(e.(*feForm), s) },
			"form:old[]":     func(r *jumpRun, e ast.Expr, s jumpState) any { return absOf(r).oldAt(e.(*feForm), s) },
		},
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"stmt:assume": run((*absRun).assumed),
			"stmt:inhale": run(func(a *absRun, x *feStmt, s jumpState) (jumpState, bool) {
				return a.assertion(x.Args[0], s, false, "inhale_error", a.at(x.Pos()))
			}),
			"stmt:exhale": run(func(a *absRun, x *feStmt, s jumpState) (jumpState, bool) {
				return a.assertion(x.Args[0], s, true, "exhale_error", a.at(x.Pos()))
			}),
			"stmt:refute": run(func(a *absRun, x *feStmt, s jumpState) (jumpState, bool) {
				a.refute(jumpClause{kind: "refute", pos: a.at(x.Pos()), parts: x.Args}, s)
				return s, true
			}),
			"stmt:assert by contra": run((*absRun).contra),
		},
		Writes: map[string]func(*feCheck, ast.Stmt) ([]string, bool){
			"stmt:assume": nothing, "stmt:inhale": nothing, "stmt:exhale": nothing, "stmt:refute": nothing,
			// What the block assigns is not seen after it, but Viper forgets it at
			// the head of a loop around it all the same.
			"stmt:assert by contra": func(c *feCheck, st ast.Stmt) ([]string, bool) {
				return feLowered{c: c}.writes(st.(*feStmt).Body[0])
			},
		},
	})
}

// assertion takes e into s, or out of it. A failure has the error site.
func (a *absRun) assertion(e ast.Expr, s jumpState, out bool, site string, at token.Position) (jumpState, bool) {
	a.site = site
	b := a.logic()
	w := &absWalk{absRun: a, pred: fmt.Sprintf("%s at %d", site, e.Pos()), snap: b.Fresh("snapshot", absSnapshot),
		scale: b.Rat(big.NewRat(1, 1)), out: out, before: s, goes: site, at: at}
	s, ok := w.walk(e, s, sliceTrue)
	return s, ok && a.err == nil
}

// assumed knows a condition, or that something is held. The site is not known,
// so an operand that may have no value leaves the function undecided.
func (a *absRun) assumed(x *feStmt, s jumpState) (jumpState, bool) {
	a.site = ""
	accesses := 0
	var know func(e ast.Expr, guard sliceBool)
	know = func(e ast.Expr, guard sliceBool) {
		if a.err != nil {
			return
		}
		e = feUnparen(e)
		here := s
		if guard.op != "true" {
			here = s.knowing(guard)
		}
		if !a.resources(e) {
			s = s.knowing(sliceImplies(guard, a.bool(e, here)))
			return
		}
		switch x := e.(type) {
		case *ast.BinaryExpr:
			if x.Op == token.LAND {
				know(x.X, guard)
				know(x.Y, guard)
				return
			}
		case *feForm:
			if x.Op == "==>" && !a.resources(x.Args[0]) {
				know(x.Args[1], sliceAll(guard, a.bool(x.Args[0], here)))
				return
			}
			if x.Op == "acc" {
				accesses++
				s = s.knowing(sliceImplies(guard, a.isHeld(e, here)))
				return
			}
		case *ast.CallExpr:
			accesses++
			s = s.knowing(sliceImplies(guard, a.isHeld(e, here)))
			return
		}
		a.stop(a.fail(e.Pos(), "unsupported assertion in assume"))
	}
	know(x.Args[0], sliceTrue)
	if accesses > 1 {
		a.stop(a.fail(x.Pos(), "several accesses in one assume")) // upstream adds them up
	}
	n := len(s.facts)
	return s, a.err == nil && (n == 0 || s.facts[n-1].op != "false")
}

// isHeld is the condition that s holds what e, an access or an instance, asks for.
func (a *absRun) isHeld(e ast.Expr, s jumpState) sliceBool {
	b := a.logic()
	target, written := a.access(e)
	amount, small, _ := a.amount(written, s, s)
	if small {
		a.stop(a.fail(e.Pos(), "a wildcard in assume"))
	}
	if a.err != nil {
		return sliceFalse
	}
	if _, ok := a.callOf(target); !ok {
		if a.cells == nil {
			a.stop(a.fail(target.Pos(), "acc of a location is unsupported in assume"))
			return sliceFalse
		}
		return termBool(a.cells.held(a.jumpRun, target, s, amount))
	}
	i, ok := a.instance(target, s)
	if !ok {
		return sliceFalse
	}
	return termBool(b.Le(amount, absStoreOf(s).held(b, i.pred.name, i.args)))
}

// contra is if !P { block; assert false }.
func (a *absRun) contra(x *feStmt, s jumpState) (jumpState, bool) {
	if n := absLeaves(a, x.Body[0]); n != nil {
		a.stop(a.fail(n.Pos(), "a jump in the block of assert by"))
		return s, false
	}
	a.site = "conditional_error"
	p := a.bool(x.Args[0], s)
	if a.err != nil {
		return s, false
	}
	a.statement(x.Body[0], "", s.knowing(sliceNot(p)), nil, func(end jumpState) {
		a.check(end, sliceFalse, failure("assert_by_error", "assert_by_contra_body_error"), a.at(x.Pos()))
	})
	return s.knowing(p), a.err == nil && p.op != "false"
}

// absLeaves is a statement that may jump out of a block, or nil. Any jump counts.
func absLeaves(a *absRun, block ast.Stmt) (out ast.Node) {
	l, ok := a.lowering.(feLowered)
	if !ok {
		return block
	}
	if u := l.c.f.feWalk(block, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.BranchStmt, *ast.ReturnStmt:
			out = n
		}
		return out == nil
	}); u != nil {
		return u
	}
	return out
}

// asserting is the value of the second operand, where the first is known. The
// check takes permissions from a copy of the state.
func (a *absRun) asserting(x *feForm, s jumpState) any {
	site, at := a.site, a.at(x.Pos())
	if site == "" {
		a.stop(unsupported(at, "asserting in a place without a known error"))
		return sliceFalse
	}
	checked, _ := a.assertion(x.Args[0], s, true, site, at)
	s.facts = checked.facts
	return a.value(x.Args[1], s)
}

// ---- old at a label

// absLabels is the store "labels": the other stores at each label that the path
// has passed. It holds no permission, so a loop does not set it aside.
type absLabels struct {
	at map[string]map[string]jumpStore
}

func absLabelsOf(s jumpState) absLabels {
	l, _ := s.stores["labels"].(absLabels)
	return l
}

func (l absLabels) in(s jumpState) jumpState {
	stores := make(map[string]jumpStore, len(s.stores)+1)
	maps.Copy(stores, s.stores)
	stores["labels"] = l
	s.stores = stores
	return s
}

func (l absLabels) key() string {
	var out strings.Builder
	for _, label := range slices.Sorted(maps.Keys(l.at)) {
		fmt.Fprintf(&out, "%s{", label)
		for _, lane := range slices.Sorted(maps.Keys(l.at[label])) {
			fmt.Fprintf(&out, "%s=%q;", lane, l.at[label][lane].key())
		}
		out.WriteString("}")
	}
	return out.String()
}

func (l absLabels) empty() jumpStore { return l }

// add keeps the later state of a label that the loop passed again.
func (l absLabels) add(r *jumpRun, other jumpStore) (jumpStore, []sliceBool) {
	m, ok := other.(absLabels)
	if !ok {
		r.stop(fmt.Errorf("native front: labels added to a store of another lane"))
		return l, nil
	}
	at := maps.Clone(l.at)
	if at == nil {
		return m, nil
	}
	maps.Copy(at, m.at)
	return absLabels{at}, nil
}

// label remembers the stores where a labelled statement starts.
func (l feLowered) label(_ *jumpRun, name string, s jumpState) jumpState {
	old := absLabelsOf(s)
	at := make(map[string]map[string]jumpStore, len(old.at)+1)
	maps.Copy(at, old.at)
	held := maps.Clone(s.stores)
	delete(held, "labels")
	at[name] = held
	return absLabels{at}.in(s)
}

// oldAt is old[L](e). A variable that is not shared has its present value.
func (a *absRun) oldAt(x *feForm, s jumpState) any {
	labels, name := absLabelsOf(s), x.Extra.(*ast.Ident).Name
	held, passed := labels.at[name]
	if !passed {
		a.stop(a.fail(x.Pos(), "old at label %s, which this path has not passed", name))
		return sliceFalse
	}
	s.stores = maps.Clone(held)
	return a.value(x.Args[0], labels.in(s))
}
