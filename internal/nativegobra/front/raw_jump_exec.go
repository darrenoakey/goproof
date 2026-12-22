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

// jumpState is one path: the value of each variable in scope and what is known.
// States are never changed in place.
type jumpState struct {
	ints     map[string]sliceInt
	bools    map[string]sliceBool
	values   map[string]jumpValue // variables of every other type
	stores   map[string]jumpStore // what is not a variable, such as the heap, by lane
	facts    []sliceBool
	abstract bool // past a loop head: any state that the invariants allow
}

// jumpValue is an immutable value that is neither a sliceInt nor a sliceBool.
type jumpValue interface {
	key() string // values with equal keys are equal in every execution
}

// jumpStore is one lane's immutable part of the state outside the variables.
type jumpStore interface {
	key() string // stores with equal keys are equal in every execution
}

func (s jumpState) knowing(b sliceBool) jumpState {
	s.facts = append(slices.Clip(s.facts), b)
	return s
}

func (s jumpState) with(name string, v any) jumpState {
	switch v := v.(type) {
	case sliceInt:
		s.ints = maps.Clone(s.ints)
		s.ints[name] = v
	case sliceBool:
		s.bools = maps.Clone(s.bools)
		s.bools[name] = v
	case jumpValue:
		values := make(map[string]jumpValue, len(s.values)+1)
		maps.Copy(values, s.values)
		values[name] = v
		s.values = values
	}
	return s
}

// within forgets the variables that are not in scope at outer. The stores stay.
func (s jumpState) within(outer jumpState) jumpState {
	s.ints, s.bools = maps.Clone(s.ints), maps.Clone(s.bools)
	maps.DeleteFunc(s.ints, func(n string, _ sliceInt) bool { _, ok := outer.ints[n]; return !ok })
	maps.DeleteFunc(s.bools, func(n string, _ sliceBool) bool { _, ok := outer.bools[n]; return !ok })
	s.values = maps.Clone(s.values)
	maps.DeleteFunc(s.values, func(n string, _ jumpValue) bool { _, ok := outer.values[n]; return !ok })
	return s
}

// jumpTarget is where the jumps of one loop go.
type jumpTarget struct {
	label             string
	breaks, continues func(jumpState)
}

type jumpRun struct {
	*jumpLane
	terms    sliceTerms
	quotient map[string]sliceInt  // by dividend and divisor
	meaning  map[string]sliceBool // what defines a quotient, by its name
	points   []slicePoint
	steps    int
	err      error
	// pkg is set by the package lane only: it names the package constants
	// and functions that an identifier can mean, and lowers calls. nil keeps
	// every other lane as it was.
	pkg  pkgNames
	deps map[string]bool // callees met, package lane only
}

// pkgNames is what the package lane adds to the executor of the jump lane.
type pkgNames interface {
	// constant is the value of a package constant named by qualifier (nil
	// for none) and name in the file of the function being lowered.
	constant(pos token.Pos, qualifier *ast.Ident, name string) (kind string, num *big.Int, b bool)
	// call lowers one call statement. The any is the result of the call,
	// nil for a call without a result.
	call(x *ast.CallExpr, s jumpState, next func(jumpState, any))
}

const (
	maxJumpSteps  = 20_000
	maxJumpPoints = 1_500
)

func (l *jumpLane) lower(fn *ast.FuncDecl) (Function, error) {
	f := Function{Name: fn.Name.Name, Position: l.at(fn.Pos()), Mathematical: true}
	r := &jumpRun{jumpLane: l, quotient: map[string]sliceInt{}, meaning: map[string]sliceBool{}}
	return r.lowerFunction(fn, f)
}

func (r *jumpRun) lowerFunction(fn *ast.FuncDecl, f Function) (Function, error) {
	s := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
	kinds := jumpScope{}
	params, err := jumpFields(r.jumpLane, fn.Type.Params, kinds)
	if err != nil {
		return f, err
	}
	for _, p := range params {
		s = r.unknown(s, p, kinds[p])
	}
	var ensures []jumpClause
	for _, q := range r.specs[r.at(fn.Pos()).Offset] {
		switch q.kind {
		case "requires":
			s = s.knowing(r.clause(q, s))
		case "ensures":
			ensures = append(ensures, q)
		}
	}
	entry := s
	results, err := jumpFields(r.jumpLane, fn.Type.Results, kinds)
	if err != nil {
		return f, err
	}
	for _, p := range results {
		if kinds[p] == "int" {
			s = s.with(p, sliceNum(0))
		} else {
			s = s.with(p, sliceFalse)
		}
	}
	list := fn.Body.List
	var ret *ast.ReturnStmt
	if n := len(list); n > 0 {
		if x, ok := list[n-1].(*ast.ReturnStmt); ok {
			ret, list = x, list[:n-1]
		}
	}
	r.block(list, s, nil, func(end jumpState) {
		// Contracts name the parameters' original values and the results.
		final := end
		final.ints, final.bools, final.values = maps.Clone(entry.ints), maps.Clone(entry.bools), maps.Clone(entry.values)
		for i, p := range results {
			var v any
			if ret != nil && len(ret.Results) != 0 {
				v = r.value(ret.Results[i], end)
			} else if kinds[p] == "int" {
				v = end.ints[p]
			} else {
				v = end.bools[p]
			}
			final = final.with(p, v)
		}
		for _, q := range ensures {
			var ok bool
			if final, ok = r.check(final, r.clause(q, final), "loop function postcondition", q.pos); !ok {
				return
			}
		}
	})
	if r.err != nil {
		return f, r.err
	}
	out := &LoopVerification{}
	if out.Entry, err = r.query(entry.facts, sliceFalse); err != nil {
		return f, r.fail(fn.Pos(), "%v", err)
	}
	for _, p := range r.points {
		facts := make([]sliceBool, len(p.facts))
		for i, x := range p.facts {
			facts[i] = x.plain
		}
		if p.Proof, err = r.query(facts, p.goal); err != nil {
			return f, unsupported(p.Position, "%v", err)
		}
		out.Obligations = append(out.Obligations, p.Obligation)
	}
	f.Loops = out
	return f, nil
}

func (r *jumpRun) unknown(s jumpState, name, kind string) jumpState {
	x := r.terms.fresh(name)
	if kind == "int" {
		return s.with(name, x)
	}
	return s.with(name, sliceRel("eq", x, sliceNum(1)))
}

// check records a point and assumes it from there on. A point that cannot hold
// ends the path: it is refuted, or the path is impossible.
func (r *jumpRun) check(s jumpState, goal sliceBool, reason string, at token.Position) (jumpState, bool) {
	if goal.op == "true" {
		return s, true
	}
	if len(r.points) >= maxJumpPoints {
		r.stop(unsupported(at, "too many paths"))
		return s, false
	}
	facts := make([]sliceFact, len(s.facts))
	for i, x := range s.facts {
		facts[i] = sliceFact{plain: x}
	}
	r.points = append(r.points, slicePoint{Obligation{Position: at, Reason: reason, Abstract: s.abstract}, facts, goal})
	return s.knowing(goal), goal.op != "false"
}

func (r *jumpRun) stop(err error) {
	if r.err == nil {
		r.err = err
	}
}

// block runs list and hands each state that falls off its end to next. A state
// that jumps goes to its target, so what follows a jump never runs.
func (r *jumpRun) block(list []ast.Stmt, s jumpState, loops []jumpTarget, next func(jumpState)) {
	if r.err != nil {
		return
	}
	if len(list) == 0 {
		next(s)
		return
	}
	if r.steps++; r.steps > maxJumpSteps {
		r.stop(r.fail(list[0].Pos(), "too many paths"))
		return
	}
	r.statement(list[0], "", s, loops, func(s jumpState) { r.block(list[1:], s, loops, next) })
}

func (r *jumpRun) statement(st ast.Stmt, label string, s jumpState, loops []jumpTarget, next func(jumpState)) {
	switch x := st.(type) {
	case *ast.EmptyStmt:
		next(s)
	case *ast.BlockStmt:
		r.block(x.List, s, loops, func(end jumpState) { next(end.within(s)) })
	case *ast.LabeledStmt:
		r.statement(x.Stmt, x.Label.Name, s, loops, next)
	case *ast.BranchStmt:
		for _, t := range slices.Backward(loops) {
			if x.Label == nil || t.label == x.Label.Name {
				if x.Tok == token.BREAK {
					t.breaks(s)
				} else {
					t.continues(s)
				}
				return
			}
		}
		r.stop(r.fail(st.Pos(), "jump without a target"))
	case *ast.IncDecStmt:
		id := x.X.(*ast.Ident)
		by := int64(1)
		if x.Tok == token.DEC {
			by = -1
		}
		next(s.with(id.Name, s.ints[id.Name].add(by)))
	case *ast.DeclStmt:
		v := x.Decl.(*ast.GenDecl).Specs[0].(*ast.ValueSpec)
		switch {
		case len(v.Values) == 1:
			next(s.with(v.Names[0].Name, r.value(v.Values[0], s)))
		case identNamed(v.Type, "int"):
			next(s.with(v.Names[0].Name, sliceNum(0)))
		default:
			next(s.with(v.Names[0].Name, sliceFalse))
		}
	case *ast.AssignStmt:
		if q, ok := r.asserts[r.at(st.Pos()).Offset]; ok {
			if s, ok := r.check(s, r.clause(q, s), "assertion", q.pos); ok {
				next(s)
			}
			return
		}
		if r.pkg != nil && len(x.Lhs) == 1 && len(x.Rhs) == 1 && x.Tok != token.ADD_ASSIGN && x.Tok != token.SUB_ASSIGN {
			if call, ok := x.Rhs[0].(*ast.CallExpr); ok {
				name := x.Lhs[0].(*ast.Ident).Name
				r.pkg.call(call, s, func(s jumpState, v any) {
					if v != nil {
						s = s.with(name, v)
					}
					next(s)
				})
				return
			}
		}
		name, v := x.Lhs[0].(*ast.Ident).Name, r.value(x.Rhs[0], s)
		if by, ok := v.(sliceInt); ok && x.Tok == token.ADD_ASSIGN {
			v = s.ints[name].plus(by, 1)
		} else if ok && x.Tok == token.SUB_ASSIGN {
			v = s.ints[name].minus(by)
		}
		next(s.with(name, v))
	case *ast.IfStmt:
		cond := r.bool(x.Cond, s)
		if cond.op != "false" {
			r.block(x.Body.List, s.knowing(cond), loops, func(end jumpState) { next(end.within(s)) })
		}
		if cond.op == "true" {
			return
		}
		if s := s.knowing(sliceNot(cond)); x.Else != nil {
			r.statement(x.Else, "", s, loops, func(end jumpState) { next(end.within(s)) })
		} else {
			next(s)
		}
	case *ast.ExprStmt:
		if r.pkg != nil {
			if call, ok := x.X.(*ast.CallExpr); ok {
				r.pkg.call(call, s, func(s jumpState, _ any) { next(s) })
				return
			}
		}
		r.stop(r.fail(st.Pos(), "unsupported statement in a function with loops"))
	case *ast.ForStmt:
		if x.Init == nil {
			r.loop(x, label, s, s, loops, next)
			return
		}
		r.statement(x.Init, "", s, loops, func(start jumpState) { r.loop(x, label, s, start, loops, next) })
	default:
		r.stop(r.fail(st.Pos(), "unsupported statement in a function with loops"))
	}
}

// loop checks the invariants on entry, one iteration from any state that they
// allow, and then what follows from any such state in which the condition is
// false. A break brings its own state, of which the invariants need not hold.
func (r *jumpRun) loop(x *ast.ForStmt, label string, outside, s jumpState, loops []jumpTarget, next func(jumpState)) {
	var invariants []jumpClause
	var measure *jumpClause
	for _, q := range r.loops[r.at(x.Pos()).Offset] {
		if q.kind == "decreases" {
			measure = &q
		} else {
			invariants = append(invariants, q)
		}
	}
	keep := func(s jumpState, reason string) (jumpState, bool) {
		for _, q := range invariants {
			var ok bool
			if s, ok = r.check(s, r.clause(q, s), reason, q.pos); !ok {
				return s, false
			}
		}
		return s, true
	}
	if len(invariants) == 0 && measure == nil {
		// Without invariants and without a measure nothing ties a written variable
		// to its entry value, so the loop is decided the only exact way there is:
		// by running it. While the condition is certainly true, one more iteration
		// from the state it produced; when it is certainly false, that state leaves.
		// A condition that cannot be decided, or the step budget, leaves it undecided.
		r.unrolled(x, label, outside, s, loops, next)
		return
	}
	if len(s.values) != 0 || len(s.stores) != 0 {
		// The head below forgets written integers and Booleans only. Any other
		// value or a heap would keep what it was before the loop.
		r.stop(r.fail(x.Pos(), "a loop with an invariant over more than integers and Booleans"))
		return
	}
	s, ok := keep(s, "loop invariant is not established")
	if !ok {
		return
	}
	head := s
	for _, name := range slices.Sorted(maps.Keys(loopWrites(x, label))) {
		if _, isInt := head.ints[name]; isInt {
			head = r.unknown(head, name, "int")
		} else if _, isBool := head.bools[name]; isBool {
			head = r.unknown(head, name, "bool")
		}
	}
	head.abstract = true
	for _, q := range invariants {
		known := r.clause(q, head)
		if known.op == "false" {
			return // no iteration and no exit
		}
		head = head.knowing(known)
	}
	condition := func(s jumpState) sliceBool {
		if x.Cond == nil {
			return sliceTrue
		}
		return r.bool(x.Cond, s)
	}
	size := func(s jumpState) sliceInt { return r.int(measure.parts[0], s) }
	leave := func(end jumpState) { next(end.within(outside)) }
	again := func(end jumpState) {
		round := func(end jumpState) {
			if measure != nil {
				// As Viper's termination plugin has it: only if the loop goes on.
				old := size(head)
				goal := sliceAny(sliceNot(condition(end)), sliceAll(sliceRel("lt", size(end), old), sliceRel("ge", old, sliceNum(0))))
				var ok bool
				if end, ok = r.check(end, goal, "loop measure may not decrease", measure.pos); !ok {
					return
				}
			}
			keep(end, "loop invariant is not preserved")
		}
		if end = end.within(head); x.Post != nil {
			r.statement(x.Post, "", end, nil, round)
		} else {
			round(end)
		}
	}
	cond := condition(head)
	if cond.op != "false" {
		inside := append(slices.Clip(loops), jumpTarget{label, leave, again})
		r.block(x.Body.List, head.knowing(cond), inside, again)
	}
	if cond.op != "true" && r.err == nil {
		leave(head.knowing(sliceNot(cond)))
	}
}

// unrolled runs a loop that has neither invariants nor a measure, exactly, by
// executing it as long as its condition is certainly true. A name declared in
// the body ends with its round and one of the init statement with the loop, on
// every way out: a later variable of that name is another one.
func (r *jumpRun) unrolled(x *ast.ForStmt, label string, outside, s jumpState, loops []jumpTarget, next func(jumpState)) {
	leave := func(end jumpState) { next(end.within(outside)) }
	seen := map[string]bool{}
	var round func(cur jumpState, depth int)
	// post runs the post statement and then the next round
	post := func(end jumpState, depth int) {
		if end = end.within(s); x.Post != nil {
			r.statement(x.Post, "", end, nil, func(end jumpState) { round(end, depth) })
		} else {
			round(end, depth)
		}
	}
	round = func(cur jumpState, depth int) {
		if r.err != nil {
			return
		}
		cond := sliceTrue
		if x.Cond != nil {
			cond = r.bool(x.Cond, cur)
		}
		switch cond.op {
		case "true":
			// A round entered with exactly the state of an earlier round never
			// ends on this path: nothing after the loop is reachable from it.
			key := stateKey(cur)
			if seen[key] {
				return
			}
			if depth > maxJumpSteps {
				r.stop(r.fail(x.Pos(), "too many paths"))
				return
			}
			seen[key] = true
			inside := append(slices.Clip(loops), jumpTarget{label, leave, func(end jumpState) { post(end, depth+1) }})
			r.block(x.Body.List, cur, inside, func(end jumpState) { post(end, depth+1) })
			delete(seen, key)
		case "false":
			leave(cur)
		default:
			// The condition depends on a value this path does not fix: a loop
			// with a symbolic bound and no invariant is outside what running
			// decides, and nothing is claimed about it.
			r.stop(r.fail(x.Pos(), "loop condition is not decided and the loop has no invariant"))
		}
	}
	round(s, 0)
}

// stateKey names a state by its variables and stores: two states with the same
// key run a loop the same way.
func stateKey(s jumpState) string {
	var b strings.Builder
	for _, n := range slices.Sorted(maps.Keys(s.ints)) {
		fmt.Fprintf(&b, "%s=%s;", n, s.ints[n])
	}
	for _, n := range slices.Sorted(maps.Keys(s.bools)) {
		fmt.Fprintf(&b, "%s=%s;", n, boolKey(s.bools[n]))
	}
	for _, n := range slices.Sorted(maps.Keys(s.values)) {
		fmt.Fprintf(&b, "%s=%q;", n, s.values[n].key())
	}
	for _, n := range slices.Sorted(maps.Keys(s.stores)) {
		fmt.Fprintf(&b, "store %s=%q;", n, s.stores[n].key())
	}
	return b.String()
}

// boolKey names a condition by its parts.
func boolKey(c sliceBool) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s(%s", c.op, c.x)
	for _, a := range c.args {
		b.WriteString("," + boolKey(a))
	}
	b.WriteString(")")
	return b.String()
}

// loopWrites is every variable that the loop can assign: by code inside it, as
// the text has it, that some edge of the control flow graph reaches. That is so
// for code on the way to a break, and not for code after a jump. The exit edge
// of a loop counts even if its condition is always true.
func loopWrites(x *ast.ForStmt, label string) map[string]bool {
	w := &jumpWrites{names: map[string]bool{}, continued: map[string]bool{}}
	w.loop(x, label)
	return w.names
}

type jumpWrites struct {
	names     map[string]bool
	loops     []string // unique keys, innermost last
	labels    []string
	continued map[string]bool // loops some reachable continue goes to
	count     int
}

func (w *jumpWrites) loop(x *ast.ForStmt, label string) {
	w.count++
	key := fmt.Sprint(w.count)
	w.loops, w.labels = append(w.loops, key), append(w.labels, label)
	falls := w.block(x.Body.List)
	w.loops, w.labels = w.loops[:len(w.loops)-1], w.labels[:len(w.labels)-1]
	if x.Post != nil && (falls || w.continued[key]) {
		w.statement(x.Post, "")
	}
}

// block reports whether its end can be reached.
func (w *jumpWrites) block(list []ast.Stmt) bool {
	for _, st := range list {
		if !w.statement(st, "") {
			return false
		}
	}
	return true
}

func (w *jumpWrites) statement(st ast.Stmt, label string) bool {
	set := func(e ast.Expr) {
		if id, ok := e.(*ast.Ident); ok {
			w.names[id.Name] = true
		}
	}
	switch x := st.(type) {
	case *ast.BlockStmt:
		return w.block(x.List)
	case *ast.LabeledStmt:
		return w.statement(x.Stmt, x.Label.Name)
	case *ast.AssignStmt:
		set(x.Lhs[0])
	case *ast.IncDecStmt:
		set(x.X)
	case *ast.IfStmt:
		yes, no := w.block(x.Body.List), true
		if x.Else != nil {
			no = w.statement(x.Else, "")
		}
		return yes || no
	case *ast.BranchStmt:
		if x.Tok == token.CONTINUE {
			for i := len(w.loops) - 1; i >= 0; i-- {
				if x.Label == nil || w.labels[i] == x.Label.Name {
					w.continued[w.loops[i]] = true
					break
				}
			}
		}
		return false
	case *ast.ForStmt:
		if x.Init != nil {
			w.statement(x.Init, "")
		}
		w.loop(x, label)
	}
	return true
}

// ---- expressions. The static checks have typed them all.

func (r *jumpRun) clause(q jumpClause, s jumpState) sliceBool {
	out := r.bool(q.parts[len(q.parts)-1], s)
	for _, e := range slices.Backward(q.parts[:len(q.parts)-1]) {
		out = sliceImplies(r.bool(e, s), out)
	}
	return out
}

// value is a sliceInt or a sliceBool.
func (r *jumpRun) value(e ast.Expr, s jumpState) any {
	kinds := make(jumpScope, len(s.ints)+len(s.bools))
	for n := range s.ints {
		kinds[n] = "int"
	}
	for n := range s.bools {
		kinds[n] = "bool"
	}
	if kind, _ := r.kind(e, kinds); kind == "bool" {
		return r.bool(e, s)
	}
	return r.int(e, s)
}

func (r *jumpRun) int(e ast.Expr, s jumpState) sliceInt {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return r.int(x.X, s)
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok {
			return sliceNum(n)
		}
	case *ast.Ident:
		if v, ok := s.ints[x.Name]; ok {
			return v
		}
		if r.pkg != nil {
			if kind, n, _ := r.pkg.constant(x.Pos(), nil, x.Name); kind == "int" {
				return sliceInt{c: new(big.Int).Set(n)}
			}
		}
	case *ast.SelectorExpr:
		if id, ok := x.X.(*ast.Ident); ok && r.pkg != nil {
			if _, local := s.ints[id.Name]; !local {
				if kind, n, _ := r.pkg.constant(x.Sel.Pos(), id, x.Sel.Name); kind == "int" {
					return sliceInt{c: new(big.Int).Set(n)}
				}
			}
		}
	case *ast.UnaryExpr:
		return sliceNum(0).minus(r.int(x.X, s))
	case *ast.BinaryExpr:
		a, b := r.int(x.X, s), r.int(x.Y, s)
		n, constant := b.known()
		small := constant && n > -1_000_000_000 && n < 1_000_000_000
		switch x.Op {
		case token.ADD:
			return a.plus(b, 1)
		case token.SUB:
			return a.minus(b)
		case token.MUL:
			if small {
				return sliceNum(0).plus(a, n)
			}
			if m, ok := a.known(); ok && m > -1_000_000_000 && m < 1_000_000_000 {
				return sliceNum(0).plus(b, m)
			}
		case token.QUO, token.REM:
			if !small || n == 0 {
				break
			}
			q := r.divide(a, n)
			if x.Op == token.QUO {
				return q
			}
			return a.plus(q, -n)
		}
	}
	r.stop(r.fail(e.Pos(), "only linear arithmetic and division by a nonzero constant are supported"))
	return sliceNum(0)
}

// divide truncates towards zero, as Go does. The remainder then has the sign
// of the dividend, or is zero.
func (r *jumpRun) divide(a sliceInt, by int64) sliceInt {
	if len(a.t) == 0 {
		return sliceInt{c: new(big.Int).Quo(a.c, big.NewInt(by))}
	}
	key := fmt.Sprintf("%s / %d", a, by)
	if q, ok := r.quotient[key]; ok {
		return q
	}
	q := r.terms.fresh("(" + key + ")")
	r.quotient[key] = q
	rest, size, zero := a.plus(q, -by), sliceNum(max(by, -by)), sliceNum(0)
	r.meaning[q.names()[0]] = sliceAny(
		sliceAll(sliceRel("ge", a, zero), sliceRel("ge", rest, zero), sliceRel("lt", rest, size)),
		sliceAll(sliceRel("lt", a, zero), sliceRel("le", rest, zero), sliceRel("lt", zero.minus(rest), size)))
	return q
}

func (r *jumpRun) bool(e ast.Expr, s jumpState) sliceBool {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return r.bool(x.X, s)
	case *ast.Ident:
		if v, ok := s.bools[x.Name]; ok {
			return v
		}
		if x.Name == "true" || x.Name == "false" {
			return sliceBool{op: x.Name}
		}
		if r.pkg != nil {
			if kind, _, b := r.pkg.constant(x.Pos(), nil, x.Name); kind == "bool" {
				return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[b]
			}
		}
	case *ast.SelectorExpr:
		if id, ok := x.X.(*ast.Ident); ok && r.pkg != nil {
			if kind, _, b := r.pkg.constant(x.Sel.Pos(), id, x.Sel.Name); kind == "bool" {
				return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[b]
			}
		}
	case *ast.UnaryExpr:
		return sliceNot(r.bool(x.X, s))
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND:
			return sliceAll(r.bool(x.X, s), r.bool(x.Y, s))
		case token.LOR:
			return sliceAny(r.bool(x.X, s), r.bool(x.Y, s))
		}
		if a, ok := r.value(x.X, s).(sliceBool); ok { // == or !=
			b := r.bool(x.Y, s)
			same := sliceAny(sliceAll(a, b), sliceAll(sliceNot(a), sliceNot(b)))
			if x.Op == token.NEQ {
				return sliceNot(same)
			}
			return same
		}
		return sliceRel(binaryOps[x.Op], r.int(x.X, s), r.int(x.Y, s))
	}
	r.stop(r.fail(e.Pos(), "unsupported condition"))
	return sliceFalse
}

// query states facts and not goal, with the meaning of every quotient that is
// mentioned. Nothing is weakened: a solution is a real failure from this state,
// and the lack of one is a proof.
func (r *jumpRun) query(facts []sliceBool, goal sliceBool) (Query, error) {
	formulas := append(slices.Clone(facts), sliceNot(goal))
	seen := map[string]bool{}
	for i := 0; i < len(formulas); i++ {
		if i > maxSliceFormulas {
			return Query{}, fmt.Errorf("loop obligation is too large")
		}
		formulas[i].atoms(func(name string) {
			if m, ok := r.meaning[name]; ok && !seen[name] {
				seen[name] = true
				formulas = append(formulas, m)
			}
		})
	}
	return sliceQuery(formulas)
}
