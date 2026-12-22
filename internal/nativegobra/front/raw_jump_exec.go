package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"math/big"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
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
	// lowering is set for files read by the shared parser only.
	lowering jumpLowering
	builder  *logic.Builder // made by logic, on first use
	entry    jumpState      // what old means: the parameters and what requires says
	site     string         // Gobra's id of the construct whose expressions are evaluated, "" if not known
}

// jumpSites gives the id that Gobra reports for each assertion that the executor
// checks, by the reason that it passes to exhale.
var jumpSites = map[string]string{
	"assertion":                         "assert_error",
	"loop function postcondition":       "postcondition_error",
	"loop invariant is not established": "invariant_establishment_error",
	"loop invariant is not preserved":   "invariant_preservation_error",
	"package call precondition":         "precondition_error",
}

const gobraReason = "gobra: "

// failure is the reason of an obligation whose failure Gobra reports as SITE:WHY.
// A site is an id such as fold_error, or a reason that exhale was given.
func failure(site, why string) string {
	if id := jumpSites[site]; id != "" {
		site = id
	}
	return gobraReason + site + ":" + why
}

// GobraID is the id in the reason of an obligation that a lane named itself.
func GobraID(reason string) (string, bool) { return strings.CutPrefix(reason, gobraReason) }

// defined records that an expression has a value, such as an index in range or
// permission to read. Gobra reports a failure as SITE:WHY, SITE being that of the
// statement or clause that is evaluated. If the site is not known, nothing is
// decided.
func (r *jumpRun) defined(s jumpState, goal sliceBool, why string, at token.Position) (jumpState, bool) {
	if r.site == "" {
		r.stop(unsupported(at, "an expression that may have no value, in a place without a known error"))
		return s, false
	}
	return r.check(s, goal, failure(r.site, why), at)
}

// jumpLowering gives the meaning of what the executor does not know. Each
// method reports whether the construct is its own. A construct that is its own
// and that it cannot model stops the run with r.stop. The executor gives a name
// one variable, so a file in which a local hides another name must be refused,
// or renamed, before it gets here.
type jumpLowering interface {
	statement(r *jumpRun, st ast.Stmt, s jumpState, loops []jumpTarget, next func(jumpState)) bool
	value(r *jumpRun, e ast.Expr, s jumpState) (any, bool)
	inhale(r *jumpRun, e ast.Expr, s jumpState) (jumpState, bool)
	exhale(r *jumpRun, e ast.Expr, s jumpState, reason string, at token.Position) (out jumpState, ok, own bool)
	fresh(r *jumpRun, name string, typ ast.Expr, s jumpState) (jumpState, bool)
	zero(r *jumpRun, typ ast.Expr) (any, bool)
	// writes names every variable that st may assign, st being a statement that
	// loopWrites does not know. known is false if that cannot be said.
	writes(st ast.Stmt) (names []string, known bool)
}

// assume adds an assertion to the state.
func (r *jumpRun) assume(q jumpClause, s jumpState) jumpState {
	r.site = "contract_not_well_formed"
	if q.kind == "invariant" {
		r.site = "invariant_not_well_formed"
	}
	if r.lowering != nil && len(q.parts) == 1 {
		if out, own := r.lowering.inhale(r, q.parts[0], s); own {
			return out
		}
	}
	return s.knowing(r.clause(q, s))
}

// demand records an assertion as an obligation and takes it out of the state.
func (r *jumpRun) demand(q jumpClause, s jumpState, reason string) (jumpState, bool) {
	switch q.kind {
	case "invariant":
		r.site = "invariant_not_well_formed"
	case "ensures":
		r.site = "contract_not_well_formed"
	default:
		r.site = jumpSites[reason]
	}
	if r.lowering != nil && len(q.parts) == 1 {
		if out, ok, own := r.lowering.exhale(r, q.parts[0], s, reason, q.pos); own {
			return out, ok && r.err == nil
		}
	}
	return r.check(s, r.clause(q, s), reason, q.pos)
}

// set gives a variable a value, and refuses one of no known form.
func (r *jumpRun) set(s jumpState, name string, v any, at token.Pos) (jumpState, bool) {
	switch v.(type) {
	case sliceInt, sliceBool, jumpValue:
		return s.with(name, v), r.err == nil
	}
	r.stop(r.fail(at, "a value of %s that is not modelled", name))
	return s, false
}

// zero is the zero value of a type.
func (r *jumpRun) zero(typ ast.Expr) any {
	if r.lowering != nil {
		if v, own := r.lowering.zero(r, typ); own {
			return v
		}
	}
	switch {
	case identNamed(typ, "int"):
		return sliceNum(0)
	case identNamed(typ, "bool"):
		return sliceFalse
	}
	return nil // set refuses it
}

type jumpField struct {
	name string
	typ  ast.Expr
}

// fields lists parameters or results. The shared checker admits any type and
// fields without a name, which get one that no source can mention.
func (r *jumpRun) fields(list *ast.FieldList, kinds jumpScope, unnamed string) ([]jumpField, error) {
	if r.lowering == nil {
		if _, err := jumpFields(r.jumpLane, list, kinds); err != nil {
			return nil, err
		}
	}
	var out []jumpField
	if list == nil {
		return nil, nil
	}
	for _, f := range list.List {
		names := f.Names
		if len(names) == 0 {
			names = []*ast.Ident{ast.NewIdent("_")}
		}
		for _, id := range names {
			name := id.Name
			if name == "_" {
				name = fmt.Sprintf("$%s%d", unnamed, len(out))
			}
			out = append(out, jumpField{name, f.Type})
		}
	}
	return out, nil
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
	params, err := r.fields(fn.Type.Params, kinds, "parameter")
	if err != nil {
		return f, err
	}
	for _, p := range params {
		if r.lowering != nil {
			if out, own := r.lowering.fresh(r, p.name, p.typ, s); own {
				s = out
				continue
			}
		}
		switch {
		case identNamed(p.typ, "int"):
			s = r.unknown(s, p.name, "int")
		case identNamed(p.typ, "bool"):
			s = r.unknown(s, p.name, "bool")
		default:
			return f, r.fail(p.typ.Pos(), "a parameter of an unsupported type")
		}
	}
	var ensures []jumpClause
	for _, q := range r.specs[r.at(fn.Pos()).Offset] {
		switch q.kind {
		case "requires":
			s = r.assume(q, s)
		case "ensures":
			ensures = append(ensures, q)
		}
	}
	entry := s
	r.entry = s
	results, err := r.fields(fn.Type.Results, kinds, "result")
	if err != nil {
		return f, err
	}
	for _, p := range results {
		s, _ = r.set(s, p.name, r.zero(p.typ), p.typ.Pos())
	}
	if r.err != nil {
		return f, r.err
	}
	list := fn.Body.List
	var ret *ast.ReturnStmt
	if n := len(list); n > 0 {
		if x, ok := list[n-1].(*ast.ReturnStmt); ok {
			ret, list = x, list[:n-1]
		}
	}
	if ret != nil && len(ret.Results) != 0 && len(ret.Results) != len(results) {
		return f, r.fail(ret.Pos(), "a return that forwards several results")
	}
	r.block(list, s, nil, func(end jumpState) {
		// Contracts name the parameters' original values and the results.
		final := end
		final.ints, final.bools, final.values = maps.Clone(entry.ints), maps.Clone(entry.bools), maps.Clone(entry.values)
		for i, p := range results {
			var v any
			if r.site = "assignment_error"; ret != nil && len(ret.Results) != 0 {
				v = r.value(ret.Results[i], end)
			} else if n, ok := end.ints[p.name]; ok {
				v = n
			} else if b, ok := end.bools[p.name]; ok {
				v = b
			} else if x, ok := end.values[p.name]; ok {
				v = x
			}
			var ok bool
			if final, ok = r.set(final, p.name, v, p.typ.Pos()); !ok {
				return
			}
		}
		for _, q := range ensures {
			var ok bool
			if final, ok = r.demand(q, final, "loop function postcondition"); !ok {
				return
			}
		}
	})
	if r.err != nil {
		return f, r.err
	}
	out := &LoopVerification{}
	if out.Entry, out.EntryTerms, err = r.query(entry.facts, sliceFalse); err != nil {
		return f, r.fail(fn.Pos(), "%v", err)
	}
	for _, p := range r.points {
		facts := make([]sliceBool, len(p.facts))
		for i, x := range p.facts {
			facts[i] = x.plain
		}
		if p.Proof, p.Terms, err = r.query(facts, p.goal); err != nil {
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
	if r.lowering != nil && r.lowering.statement(r, st, s, loops, next) {
		return
	}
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
		id, ok := x.X.(*ast.Ident)
		if ok {
			_, ok = s.ints[id.Name]
		}
		if !ok {
			r.stop(r.fail(st.Pos(), "an increment of something that is not an integer variable"))
			return
		}
		by := int64(1)
		if x.Tok == token.DEC {
			by = -1
		}
		next(s.with(id.Name, s.ints[id.Name].add(by)))
	case *ast.DeclStmt:
		d, ok := x.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
			r.stop(r.fail(st.Pos(), "a declaration that is not one variable"))
			return
		}
		v := d.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || len(v.Values) > 1 {
			r.stop(r.fail(st.Pos(), "a declaration that is not one variable"))
			return
		}
		var to any
		if r.site = "assignment_error"; len(v.Values) == 1 {
			to = r.value(v.Values[0], s)
		} else {
			to = r.zero(v.Type)
		}
		if s, ok := r.set(s, v.Names[0].Name, to, st.Pos()); ok {
			next(s)
		}
	case *ast.AssignStmt:
		if q, ok := r.asserts[r.at(st.Pos()).Offset]; ok {
			if s, ok := r.demand(q, s, "assertion"); ok {
				next(s)
			}
			return
		}
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			r.stop(r.fail(st.Pos(), "an assignment of several values"))
			return
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok {
			r.stop(r.fail(st.Pos(), "an assignment to something that is not a variable"))
			return
		}
		if r.pkg != nil && x.Tok != token.ADD_ASSIGN && x.Tok != token.SUB_ASSIGN {
			if call, ok := x.Rhs[0].(*ast.CallExpr); ok {
				name := id.Name
				r.site = ""
				r.pkg.call(call, s, func(s jumpState, v any) {
					if v != nil {
						s = s.with(name, v)
					}
					next(s)
				})
				return
			}
		}
		r.site = "assignment_error"
		name, v := id.Name, r.value(x.Rhs[0], s)
		if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
			by, isInt := v.(sliceInt)
			old, had := s.ints[name]
			switch {
			case isInt && had && x.Tok == token.ADD_ASSIGN:
				v = old.plus(by, 1)
			case isInt && had && x.Tok == token.SUB_ASSIGN:
				v = old.minus(by)
			default:
				r.stop(r.fail(st.Pos(), "unsupported operator %s", x.Tok))
				return
			}
		}
		if s, ok := r.set(s, name, v, st.Pos()); ok {
			next(s)
		}
	case *ast.IfStmt:
		if x.Init != nil {
			rest := *x
			rest.Init = nil
			r.statement(x.Init, "", s, nil, func(in jumpState) {
				r.statement(&rest, "", in, loops, func(end jumpState) { next(end.within(s)) })
			})
			return
		}
		r.site = "conditional_error"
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
				r.site = ""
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
			if s, ok = r.demand(q, s, reason); !ok {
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
	written, unknown := loopWrites(x, label, r.lowering)
	if unknown != nil {
		r.stop(r.fail(unknown.Pos(), "a statement in a loop with an invariant whose effect is not known"))
		return
	}
	for _, name := range slices.Sorted(maps.Keys(written)) {
		if _, isInt := head.ints[name]; isInt {
			head = r.unknown(head, name, "int")
		} else if _, isBool := head.bools[name]; isBool {
			head = r.unknown(head, name, "bool")
		}
	}
	head.abstract = true
	for _, q := range invariants {
		head = r.assume(q, head)
		if n := len(head.facts); r.err != nil || n != 0 && head.facts[n-1].op == "false" {
			return // refused, or no iteration and no exit
		}
	}
	if len(head.stores) != 0 {
		r.stop(r.fail(x.Pos(), "a loop with an invariant over more than integers and Booleans"))
		return
	}
	condition := func(s jumpState) sliceBool {
		if x.Cond == nil {
			return sliceTrue
		}
		r.site = "for_loop_error"
		return r.bool(x.Cond, s)
	}
	size := func(s jumpState) sliceInt {
		r.site = ""
		return r.int(measure.parts[0], s)
	}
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
			r.site = "for_loop_error"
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
	if c.term != nil {
		b.WriteString(" " + c.term.Key())
	}
	b.WriteString(")")
	return b.String()
}

// loopWrites is every variable that the loop can assign: by code inside it, as
// the text has it, that some edge of the control flow graph reaches. That is so
// for code on the way to a break, and not for code after a jump. The exit edge
// of a loop counts even if its condition is always true. unknown is a statement
// whose writes cannot be told, if there is one: the names are then not complete.
func loopWrites(x *ast.ForStmt, label string, lowering jumpLowering) (names map[string]bool, unknown ast.Stmt) {
	w := &jumpWrites{names: map[string]bool{}, continued: map[string]bool{}, lowering: lowering}
	w.loop(x, label)
	return w.names, w.unknown
}

type jumpWrites struct {
	names     map[string]bool
	loops     []string // unique keys, innermost last
	labels    []string
	continued map[string]bool // loops some reachable continue goes to
	count     int
	lowering  jumpLowering
	unknown   ast.Stmt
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
	set := func(es ...ast.Expr) {
		for _, e := range es {
			if id, ok := e.(*ast.Ident); ok {
				w.names[id.Name] = true
			} else {
				w.unknown = st
			}
		}
	}
	switch x := st.(type) {
	case *ast.EmptyStmt, *ast.DeclStmt: // at most a new name
	case *ast.ExprStmt:
		// A call of the package lane assigns no variable of its caller. One of
		// a closure may.
		if w.lowering != nil {
			names, known := w.lowering.writes(st)
			if !known {
				w.unknown = st
			}
			for _, n := range names {
				w.names[n] = true
			}
		}
	case *ast.BlockStmt:
		return w.block(x.List)
	case *ast.LabeledStmt:
		return w.statement(x.Stmt, x.Label.Name)
	case *ast.AssignStmt:
		set(x.Lhs...)
	case *ast.IncDecStmt:
		set(x.X)
	case *ast.IfStmt:
		if x.Init != nil {
			w.statement(x.Init, "")
		}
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
	default:
		if w.lowering != nil {
			if names, known := w.lowering.writes(st); known {
				for _, n := range names {
					w.names[n] = true
				}
				return true
			}
		}
		w.unknown = st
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

// value is a sliceInt, a sliceBool or, with a lowering, a jumpValue.
func (r *jumpRun) value(e ast.Expr, s jumpState) any {
	if r.lowering != nil {
		return r.shared(e, s)
	}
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

// shared is value for a file of the shared parser. Its checker has typed the
// file, so the operator tells a condition from an integer.
func (r *jumpRun) shared(e ast.Expr, s jumpState) any {
	if v, own := r.lowering.value(r, e, s); own {
		return v
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return r.shared(x.X, s)
	case *ast.Ident:
		if v, ok := s.values[x.Name]; ok {
			return v
		}
		if _, ok := s.bools[x.Name]; ok || x.Name == "true" || x.Name == "false" {
			return r.bool(e, s)
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			return r.bool(e, s)
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND, token.LOR, token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return r.bool(e, s)
		}
	}
	return r.int(e, s)
}

func (r *jumpRun) int(e ast.Expr, s jumpState) sliceInt {
	if r.lowering != nil {
		if v, own := r.lowering.value(r, e, s); own {
			if n, ok := v.(sliceInt); ok {
				return n
			}
			r.stop(r.fail(e.Pos(), "an integer was expected"))
			return sliceNum(0)
		}
	}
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
	if r.lowering != nil {
		if v, own := r.lowering.value(r, e, s); own {
			if b, ok := v.(sliceBool); ok {
				return b
			}
			r.stop(r.fail(e.Pos(), "a condition was expected"))
			return sliceFalse
		}
	}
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
//
// If a formula has a term, the whole query is one over terms, and the linear one
// is empty and must not be used.
func (r *jumpRun) query(facts []sliceBool, goal sliceBool) (Query, *TermQuery, error) {
	formulas := append(slices.Clone(facts), sliceNot(goal))
	seen := map[string]bool{}
	for i := 0; i < len(formulas); i++ {
		if i > maxSliceFormulas {
			return Query{}, nil, fmt.Errorf("loop obligation is too large")
		}
		formulas[i].atoms(func(name string) {
			if m, ok := r.meaning[name]; ok && !seen[name] {
				seen[name] = true
				formulas = append(formulas, m)
			}
		})
	}
	if slices.ContainsFunc(formulas, sliceBool.hasTerm) {
		assumed := slices.Delete(slices.Clone(formulas), len(facts), len(facts)+1) // all but the negated goal
		terms, err := r.termQuery(assumed, goal)
		return Query{}, terms, err
	}
	q, err := sliceQuery(formulas)
	return q, nil, err
}
