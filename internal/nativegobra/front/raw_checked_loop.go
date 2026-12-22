package front

// Raw checked loop obligation placement. The pinned Gobra
// OverflowChecksTransform (commit d2c5af5, While case, lines 92-96) rewrites
//
//	While(cond, invs, tm, body)  =>  Seqn(Assert(inBounds(cond)), While(cond, invs, tm, body))
//
// so the condition's overflow Assert is hoisted out of the While onto the
// pre-loop state and checked there once; the While itself receives the raw
// condition and performs no head check of it. Gobra's int is unbounded, so
// the body is verified for an arbitrary head satisfying invariant && cond in
// mathematical arithmetic. The helpers below reproduce exactly that
// placement for raw checked source. Ordinary Go loops keep the generic cut,
// which checks the wrapped guard on the arbitrary head.

import "go/ast"

// checkedGuardBeforeLoop records every overflow obligation of a raw checked
// loop's condition on the pre-loop state s, immediately before the havoc. It
// is the hoisted Assert of the transform: concrete, so it proves for
// x := 0 at the pinned whileCheck and is a genuine source counterexample at
// the condition's site when the pre-loop state really overflows.
func (l *lowerer) checkedGuardBeforeLoop(cond ast.Expr, s state) error {
	_, err := l.evaluation(s).expr(cond, s.path)
	return err
}

// mathematicalGuard lowers a raw checked loop's condition on the cut head as
// Gobra's While does: unbounded mathematical arithmetic that records no
// overflow obligation. Under it a head such as MaxInt32 satisfies x + 1 > 0,
// so the body's assignment obligation is reachable exactly as upstream. Go
// itself wraps that guard and exits first; the resulting refutation is a
// Gobra loop-head obligation and never a Go execution witness.
//
// Only when the guard holds arithmetic whose mathematical and wrapped
// readings differ is the function marked HasCheckedLoopCut: the finite
// backend would wrap that arithmetic and prove the guarded body goals
// vacuously, so only the exact backend may check it. A pure comparison
// guard is identical in both readings and stays on the finite backend.
func (l *lowerer) mathematicalGuard(cond ast.Expr, head state) (*Expr, error) {
	ev := l.evaluation(head)
	ev.mathematical = true
	ev.record = refuseHeadCheck // the While receives the raw condition; no head check
	term, err := ev.expr(cond, head.path)
	if err != nil {
		return nil, err
	}
	if holdsExactArithmetic(term) {
		l.function.HasCheckedLoopCut = true
	}
	return term, nil
}

// refuseHeadCheck rejects a guard operation that Gobra's unchecked While
// condition cannot lower mathematically. It fails closed at the guard site:
// the loop is unsupported, never proved.
func refuseHeadCheck(_ *Expr, g Goal) error {
	return unsupported(g.Position, "checked loop condition operation is unsupported in the mathematical loop head")
}

// holdsExactArithmetic reports whether a lowered guard contains exact
// (unbounded) arithmetic, i.e. whether its mathematical and wrapped
// readings can differ.
func holdsExactArithmetic(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Exact {
		return true
	}
	for _, a := range e.Args {
		if holdsExactArithmetic(a) {
			return true
		}
	}
	return false
}

// LoopHeadWitness lists, in declaration order, the havocked head inputs
// (names containing '#') a loop-head-cut goal's condition mentions. They are
// loop-head values, so a caller reports them as an abstract model and never
// as source parameters.
func LoopHeadWitness(f Function, condition *Expr) []*Expr {
	mentioned := make(map[*Expr]bool)
	var collect func(*Expr)
	collect = func(e *Expr) {
		if e == nil || mentioned[e] {
			return
		}
		mentioned[e] = true
		for _, a := range e.Args {
			collect(a)
		}
	}
	collect(condition)
	var out []*Expr
	for _, in := range f.Inputs {
		if in.Op == "var" && mentioned[in] && containsHash(in.Name) {
			out = append(out, in)
		}
	}
	return out
}

func containsHash(name string) bool {
	for i := 0; i < len(name); i++ {
		if name[i] == '#' {
			return true
		}
	}
	return false
}
