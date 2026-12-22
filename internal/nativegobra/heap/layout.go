package heap

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"math/big"
	"strings"
)

// Layouts lists the ways n pointers can alias each other and nil.
// Each set partition of the formals and a distinguished nil element has
// precisely one representative: class 0 contains nil; each new positive
// class gets the next index on its first occurrence in formal order.
func Layouts(n int) []Layout {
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
	entryReadable    [maxPointers + 1]bool
	initial, current [maxPointers + 1]*Expr
	result           *Expr
	goals            *obligations
	deferred         []invocation
	invocation       token.Pos
	exited           bool
	locals           map[types.Object]*Expr
	scalars          []*Expr
}

type goalKey struct {
	pos, invocation token.Pos
	reason          string
}
type obligations struct {
	goals []Goal
	slots map[goalKey]int
	parts []int // record lane only: the conjunct each goal came from
}

func (s *source) lower() Function {
	f := Function{Name: s.fn.Name.Name, Position: s.pos(s.fn.Pos()), Pointers: s.pointers, Layouts: Layouts(len(s.pointers)), Width: s.width, Mathematical: s.mathematical, Dependencies: s.deps, Scalars: s.scalars}
	selector := &Expr{Op: "var", Width: 8, Name: "$heap-layout"}
	f.Inputs = append(f.Inputs, selector)
	for i := range s.pointers {
		f.Inputs = append(f.Inputs, &Expr{Op: "var", Width: s.width, Signed: s.width > 0, MathInt: s.mathematical, Name: fmt.Sprintf("$heap-entry-%d", i+1)})
	}
	var scalars []*Expr
	for i := range s.scalars {
		scalars = append(scalars, &Expr{Op: "var", Name: fmt.Sprintf("$heap-scalar-%d", i), Width: s.width, Signed: true, MathInt: s.mathematical})
	}
	f.Inputs = append(f.Inputs, scalars...)
	goals := &obligations{slots: make(map[goalKey]int)}
	feasible := truth(false)
	for i, l := range f.Layouts {
		w := world{source: s, layout: l, guard: boolTerm("eq", selector, &Expr{Op: "const", Width: 8, Bits: uint64(i)}), goals: goals, scalars: scalars}
		copy(w.initial[1:], f.Inputs[1:len(f.Pointers)+1])
		w.initial[0] = &Expr{Op: "const", Width: s.width, Signed: s.width > 0} // placeholder for ill-defined paths; cannot prove those accesses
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
	w.guard = pre
	for _, end := range w.walk(w.source.steps) {
		end.finishDeferred()
		for _, q := range w.source.ensures {
			end.ensure(q)
		}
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
	for i := range w.held {
		w.entryReadable[i] = w.held[i].Sign() > 0
	}
	return true
}

// clone duplicates mutable permission counters and the defer stack. Terms,
// layouts, and invocation plans are immutable and safe to share.
func (w *world) clone() *world {
	out := *w
	out.locals = maps.Clone(w.locals)
	out.deferred = append([]invocation(nil), w.deferred...)
	for i := range w.held {
		out.held[i] = big.Rat{}
		out.held[i].Set(&w.held[i])
		out.returned[i] = big.Rat{}
		out.returned[i].Set(&w.returned[i])
	}
	return &out
}

func (w *world) walk(steps []step) []*world {
	paths := []*world{w}
	for _, st := range steps {
		var next []*world
		for _, p := range paths {
			if p.exited {
				next = append(next, p)
				continue
			}
			if st.branch == nil {
				p.execute(st)
				next = append(next, p)
				continue
			}
			cond := p.eval(st.branch.cond, truth(true), st.pos, true)
			yes, no := p.clone(), p
			yes.guard = and(p.guard, cond)
			no.guard = and(p.guard, not(cond))
			next = append(next, yes.walk(st.branch.then)...)
			next = append(next, no.walk(st.branch.otherwise)...)
		}
		paths = next
	}
	return paths
}

func (w *world) finishDeferred() {
	for i := len(w.deferred) - 1; i >= 0; i-- {
		w.invoke(w.deferred[i])
	}
}

func (w *world) execute(st step) {
	if st.exit {
		if st.rhs != nil {
			w.result = w.eval(st.rhs, truth(true), st.pos, true)
		}
		w.exited = true
		return
	}
	if st.call != nil {
		capture := w.capture(st.call)
		if st.call.deferred {
			w.deferred = append(w.deferred, capture)
		} else {
			w.invoke(capture)
		}
		return
	}
	rhs := w.eval(st.rhs, truth(true), st.pos, true)
	if st.local != nil {
		if w.locals == nil {
			w.locals = make(map[types.Object]*Expr)
		}
		w.locals[st.local] = rhs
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
	key := goalKey{pos, w.invocation, reason}
	if w.invocation.IsValid() {
		pos = w.invocation
		reason = "deferred/call body: " + reason
	}
	cond := not(and(w.guard, not(condition)))
	if i, ok := w.goals.slots[key]; ok {
		g := &w.goals.goals[i]
		g.Condition = and(g.Condition, cond)
		return
	}
	w.goals.slots[key] = len(w.goals.goals)
	w.goals.goals = append(w.goals.goals, Goal{Condition: cond, Reason: reason, Position: w.source.pos(pos), ModelBoundary: strings.HasPrefix(reason, "outside finite heap specification:")})
}

func (w *world) eval(v *value, path *Expr, pos token.Pos, check bool) *Expr {
	switch v.op {
	case "bool":
		return truth(v.yes)
	case "local":
		return w.locals[v.local]
	case "conditional":
		cond := w.eval(v.condition, path, pos, check)
		yes := w.eval(v.left, and(path, cond), pos, check)
		no := w.eval(v.right, and(path, not(cond)), pos, check)
		return or(and(cond, yes), and(not(cond), no))
	case "scalar":
		return w.scalars[v.index]
	case "int":
		return &Expr{Op: "const", Width: v.width, Signed: true, Bits: v.bits}
	case "result":
		return w.result
	case "add", "sub", "mul":
		a, b := w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check)
		reason := "heap integer overflow: " + v.op
		if v.logical {
			reason = "outside finite heap specification: " + v.op
		}
		if check && !w.source.mathematical {
			w.check(pos, reason, not(and(path, not(boolTerm(v.op+"fits", a, b)))))
		}
		return &Expr{Op: v.op, Width: v.width, Signed: true, Exact: v.logical || w.source.mathematical, Args: []*Expr{a, b}}
	case "lt", "le", "gt", "ge":
		return boolTerm(v.op, w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check))
	case "read", "old":
		return w.load(v, path, pos, check)
	case "not":
		return not(w.eval(v.left, path, pos, check))
	case "eq":
		if v.left.ptr {
			return truth(w.ref(v.left.index) == w.ref(v.right.index))
		}
		left, right := w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check)
		if w.source.mathematical && exactHeapIdentity(left, right, 0) {
			return truth(true)
		}
		return boolTerm("eq", left, right)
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
		positive := w.held[cell].Sign() > 0
		if v.op == "old" {
			positive = w.entryReadable[cell]
		}
		w.check(pos, kind+" requires positive permission", not(and(path, truth(cell != 0 && !positive))))
	}
	if v.op == "old" {
		return w.initial[cell]
	}
	return w.current[cell]
}

// Recognize identical terms in the total mathematical integer language
// after generating all access/definedness obligations. This is reflexivity,
// not a nonlinear solver or equality inferred between unrelated expressions.
// Distinct variables never match, even if their textual names coincide.
func exactHeapIdentity(a, b *Expr, depth int) bool {
	if a == b {
		return true
	}
	if depth >= 32 || a.Op != b.Op || a.Width <= 0 || a.Width != b.Width || a.Signed != b.Signed {
		return false
	}
	switch a.Op {
	case "const":
		return a.Bits == b.Bits
	case "add", "sub", "mul":
		return a.Exact && b.Exact && exactHeapIdentity(a.Args[0], b.Args[0], depth+1) && exactHeapIdentity(a.Args[1], b.Args[1], depth+1)
	default:
		return false
	}
}
