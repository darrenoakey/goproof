package heap

import (
	"fmt"
	"go/token"
	"math/big"
)

// Each set partition of the formals and a distinguished nil element has
// precisely one representative: class 0 contains nil; each new positive
// class gets the next index on its first occurrence in formal order.
func layouts(n int) []Layout {
	var all []Layout
	var enumerate func([]int, int)
	enumerate = func(prefix []int, used int) {
		if len(prefix) == n {
			all = append(all, Layout{References: append([]int(nil), prefix...)})
			return
		}
		for cell := 0; cell <= used+1; cell++ {
			enumerate(append(prefix, cell), max(cell, used))
		}
	}
	enumerate(nil, 0)
	return all
}

type world struct {
	source           *source
	layout           Layout
	guard            *Expr
	held, returned   [maxPointers + 1]big.Rat
	initial, current [maxPointers + 1]*Expr
	result           *Expr
	goals            *obligations
}

type goalKey struct {
	pos    token.Pos
	reason string
}
type obligations struct {
	goals []Goal
	slots map[goalKey]int
}

func (s *source) lower() Function {
	f := Function{Name: s.fn.Name.Name, Position: s.pos(s.fn.Pos()), Pointers: s.pointers, Layouts: layouts(len(s.pointers))}
	selector := &Expr{Op: "var", Width: 8, Name: "$heap-layout"}
	f.Inputs = append(f.Inputs, selector)
	for i := range s.pointers {
		f.Inputs = append(f.Inputs, &Expr{Op: "var", Name: fmt.Sprintf("$heap-entry-%d", i+1)})
	}
	goals := &obligations{slots: make(map[goalKey]int)}
	feasible := truth(false)
	for i, l := range f.Layouts {
		w := world{source: s, layout: l, guard: boolTerm("eq", selector, &Expr{Op: "const", Width: 8, Bits: uint64(i)}), goals: goals}
		copy(w.initial[1:], f.Inputs[1:])
		w.initial[0] = truth(false) // placeholder for ill-defined paths; cannot prove those accesses
		w.current = w.initial
		precondition := w.run()
		feasible = or(feasible, precondition)
	}
	f.Assumptions = []*Expr{feasible}
	f.Goals = goals.goals
	// An inconsistent precondition must reach the caller's satisfiability gate,
	// rather than look like malformed output with no VCs.
	if len(f.Goals) == 0 {
		f.Goals = []Goal{{Condition: truth(true), Reason: "heap postcondition", Position: f.Position}}
	}
	return f
}

func or(a, b *Expr) *Expr { return not(and(not(a), not(b))) }

func (w *world) run() *Expr {
	if !w.resources() {
		return truth(false)
	}
	pre := w.guard
	for _, q := range w.source.requires {
		if q.permission == nil {
			pre = and(pre, w.eval(q.predicate, truth(true), q.pos, false))
		}
	}
	for _, step := range w.source.steps {
		w.execute(step)
	}
	for _, q := range w.source.ensures {
		w.ensure(q)
	}
	return pre
}

func (w *world) resources() bool {
	full := big.NewRat(1, 1)
	for _, q := range w.source.requires {
		if q.permission == nil {
			continue
		}
		cell := w.layout.References[q.ptr]
		if cell == 0 || w.held[cell].Add(&w.held[cell], q.permission).Cmp(full) > 0 {
			return false
		}
	}
	return true
}

func (w *world) execute(st step) {
	rhs := w.eval(st.rhs, truth(true), st.pos, true)
	if st.target == -1 {
		w.result = rhs
		return
	}
	cell := w.layout.References[st.target]
	w.check(st.pos, "heap write requires nonnull pointer", truth(cell != 0))
	w.check(st.pos, "heap write requires full permission", truth(cell == 0 || w.held[cell].Cmp(big.NewRat(1, 1)) == 0))
	if cell != 0 {
		w.current[cell] = rhs
	}
}

func (w *world) ensure(q clause) {
	if q.permission == nil {
		w.check(q.pos, "heap postcondition", w.eval(q.predicate, truth(true), q.pos, true))
		return
	}
	cell := w.layout.References[q.ptr]
	w.check(q.pos, "heap postcondition acc requires nonnull pointer", truth(cell != 0))
	owed := w.returned[cell].Add(&w.returned[cell], q.permission)
	w.check(q.pos, "heap postcondition acc exceeds owned permission", truth(cell == 0 || owed.Cmp(&w.held[cell]) <= 0))
}

func (w *world) check(pos token.Pos, reason string, condition *Expr) {
	key := goalKey{pos, reason}
	cond := not(and(w.guard, not(condition)))
	if i, ok := w.goals.slots[key]; ok {
		g := &w.goals.goals[i]
		g.Condition = and(g.Condition, cond)
		return
	}
	w.goals.slots[key] = len(w.goals.goals)
	w.goals.goals = append(w.goals.goals, Goal{Condition: cond, Reason: reason, Position: w.source.pos(pos)})
}

func (w *world) eval(v *value, path *Expr, pos token.Pos, check bool) *Expr {
	switch v.op {
	case "bool":
		return truth(v.yes)
	case "result":
		return w.result
	case "read", "old":
		return w.load(v, path, pos, check)
	case "not":
		return not(w.eval(v.left, path, pos, check))
	case "eq":
		if v.left.ptr {
			return truth(w.ref(v.left.index) == w.ref(v.right.index))
		}
		return boolTerm("eq", w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check))
	case "and":
		left := w.eval(v.left, path, pos, check)
		return and(left, w.eval(v.right, and(path, left), pos, check))
	case "or":
		left := w.eval(v.left, path, pos, check)
		return or(left, w.eval(v.right, and(path, not(left)), pos, check))
	default:
		panic("heap: internal untyped expression")
	}
}

func (w *world) ref(i int) int {
	if i == -1 {
		return 0
	}
	return w.layout.References[i]
}

func (w *world) load(v *value, path *Expr, pos token.Pos, check bool) *Expr {
	cell := w.ref(v.index)
	if check {
		kind := "heap read"
		if v.op == "old" {
			kind = "heap old read"
		}
		w.check(pos, kind+" requires nonnull pointer", not(and(path, truth(cell == 0))))
		w.check(pos, kind+" requires positive permission", not(and(path, truth(cell != 0 && w.held[cell].Sign() == 0))))
	}
	if v.op == "old" {
		return w.initial[cell]
	}
	return w.current[cell]
}
