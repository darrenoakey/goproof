package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Calls of declared functions and methods, as Gobra encodes them: a call of a
// function that is not pure takes what requires says out of the state, gets any
// results and assumes ensures, in which old is the state of the call. A call of a
// pure function is an expression: its body with the arguments put in, or an
// unknown function of the arguments if the body is not visible.
//
// Refused: a pure function whose recursion is not of the form in inductive, or that is
// recursive and reads memory; a pure function that reads memory and has no
// visible body; variadic parameters; a receiver that Go would dereference or take the
// address of; methods of embedded fields; an argument whose value has another form
// than the parameter, such as an integer for a permission.

// feTargets is what is recorded for a call statement whose results are used: the
// variables that take them, in order.
type feTargets []*ast.Ident

// functionName is the name of a function or method in the program. The receivers T, *T
// and gpointer[T] give p.T.m, p.(*T).m and p.gpointer[T].m.
func (c *feCheck) functionName(fn *ast.FuncDecl) string {
	name := c.home(fn) + "."
	if fn.Recv != nil {
		t, form := feUnparen(fn.Recv.List[0].Type), "%s."
		if p, ok := t.(*ast.StarExpr); ok {
			t, form = feUnparen(p.X), "(*%s)."
		} else if f, ok := t.(*feForm); ok && f.Op == "gpointer" {
			t, form = feUnparen(feFirstExpr(f.Args)), "gpointer[%s]."
		}
		if id, ok := t.(*ast.Ident); ok {
			name += fmt.Sprintf(form, id.Name)
		}
	}
	return name + fn.Name.Name
}

// calls are the declared functions that code of n calls, pure or not, wherever the
// call is and whether or not a path leads to it.
func (c *feCheck) calls(n ast.Node, pure bool) (out []*feEntity) {
	c.f.feWalk(n, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok && feExprStem(x) == "call" {
			if f := c.callee(x); f != nil && f.spec.pure == pure {
				out = append(out, f)
			}
		}
		return true
	})
	return out
}

// reaches reports whether from calls to, directly or through others of its kind:
// those that are pure, whose contracts count as well, or those that are not.
//
// A call of a method of an interface may run any method of that name.
func (c *feCheck) reaches(from, to *ast.FuncDecl, pure bool) bool {
	seen, next := map[*ast.FuncDecl]bool{}, []*ast.FuncDecl{from}
	for len(next) != 0 {
		fn := next[0]
		next = next[1:]
		var n ast.Node = fn
		if !pure {
			if fn.Body == nil {
				continue
			}
			n = fn.Body
		}
		callees := c.calls(n, pure)
		for _, callee := range callees {
			if callee.ofInterface() {
				callees = append(callees, c.implementations(callee)...)
			}
		}
		for _, callee := range callees {
			if callee.fn == to {
				return true
			}
			if !seen[callee.fn] {
				seen[callee.fn] = true
				next = append(next, callee.fn)
			}
		}
	}
	return false
}

// ofInterface reports whether a method is one that an interface asks for: it has no
// receiver of its own.
func (n *feEntity) ofInterface() bool { return n.kind == "method" && n.fn != nil && n.fn.Recv == nil }

// implementations are the declared methods that a call of an interface's method may
// run: all of its name, in any package of the run.
func (c *feCheck) implementations(n *feEntity) (out []*feEntity) {
	for _, methods := range c.methods {
		if m := methods[n.fn.Name.Name]; m != nil && !m.ofInterface() {
			out = append(out, m)
		}
	}
	return out
}

// feCallOf is the call that e is, also behind reveal.
func feCallOf(e ast.Expr) (x *ast.CallExpr, revealed bool) {
	e = feUnparen(e)
	if f, ok := e.(*feForm); ok && f.Op == "reveal" {
		e, revealed = feUnparen(f.Args[0]), true
	}
	x, _ = e.(*ast.CallExpr)
	return x, revealed
}

// called is the declared function that e calls, or nil if e is anything else.
func (l feLowered) called(e ast.Expr) (x *ast.CallExpr, n *feEntity, revealed bool) {
	x, revealed = feCallOf(e)
	if x == nil || feExprStem(x) != "call" || l.c.asType[feUnparen(x.Fun)] {
		return nil, nil, false
	}
	if n = l.c.callee(x); n == nil {
		return nil, nil, false
	}
	return x, n, revealed
}

// feSameForm reports whether a value of one type can stand for one of the other as
// it is.
func feSameForm(from, to *feType) bool {
	if feBad(from) || feBad(to) {
		return false
	}
	if a, b := feScalar(from), feScalar(to); a != "" || b != "" {
		return a == b
	}
	return feSame(feUnder(feSingle(from)), feUnder(feSingle(to)))
}

// feFieldName is the name that the executor has for a parameter or result.
func feFieldName(id *ast.Ident, unnamed string, i int) string {
	if id == nil || id.Name == "_" {
		return fmt.Sprintf("$%s%d", unnamed, i)
	}
	return id.Name
}

// bound is s with the variables of the callee instead of those of the caller: its
// receiver and parameters have the values of the arguments.
func (l feLowered) bound(r *jumpRun, x *ast.CallExpr, n *feEntity, s jumpState) (in jumpState, ok bool) {
	c := l.c
	stop := func(at ast.Node, what string) (jumpState, bool) {
		r.stop(r.fail(at.Pos(), "%s", what))
		return s, false
	}
	in = s
	in.ints, in.bools, in.values = map[string]sliceInt{}, map[string]sliceBool{}, nil
	type parameter struct {
		name string
		typ  *feType
	}
	var to []parameter
	args := x.Args
	if n.kind == "method" {
		sel, isSel := feUnparen(x.Fun).(*ast.SelectorExpr)
		switch {
		case !isSel || n.ofInterface() && feLowerings.Through == nil:
			return stop(x, "a call of a method without a declaration")
		case len(c.promoted[sel.Sel]) != 0:
			return stop(x, "a call of a method of an embedded field")
		case n.ofInterface():
			if in, ok = feLowerings.Through(r, x, n, s, in); !ok || r.err != nil {
				return in, false
			}
		default:
			args = append([]ast.Expr{sel.X}, args...)
			feParams(n.fn.Recv, func(f *ast.Field, id *ast.Ident) {
				to = append(to, parameter{feFieldName(id, "receiver", 0), c.typeOf(f.Type)})
			})
		}
	}
	i := 0
	feParams(n.fn.Type.Params, func(f *ast.Field, id *ast.Ident) {
		to = append(to, parameter{feFieldName(id, "parameter", i), c.typeOf(f.Type)})
		i++
	})
	if len(to) != len(args) {
		return stop(x, "a call that forwards results or has a variadic parameter")
	}
	for i, a := range args {
		v := r.value(a, s)
		if !l.fits(a, to[i].typ) {
			v = r.converted(v, c.typeOf(a), to[i].typ, a.Pos())
		}
		if r.err != nil {
			return s, false
		}
		if in, ok = r.set(in, to[i].name, v, a.Pos()); !ok {
			return s, false
		}
	}
	return in, true
}

// knows adds an assertion of a contract to the state.
func (l feLowered) knows(r *jumpRun, e ast.Expr, s jumpState) jumpState {
	if out, own := l.inhale(r, e, s); own {
		return out
	}
	return s.knowing(r.bool(e, s))
}

// from runs f with entry as the state that old means.
func (r *jumpRun) from(entry jumpState, f func()) {
	old := r.entry
	r.entry = entry
	f()
	r.entry = old
}

const (
	feCallReason   = "package call precondition"
	feContractSite = "contract_not_well_formed"
)

// demandsOnly drops, from the points recorded since the first given one, those that
// ask whether a clause of the callee has a value: contract checks that once, with the
// callee, on which the caller depends. They have the site of a contract, or are the
// requires of a pure function that the clause calls, at that call. Every other point
// stays, such as the clause itself and a permission that it takes.
func (r *jumpRun) demandsOnly(first int, call token.Position) {
	kept := slices.DeleteFunc(r.points[first:], func(p slicePoint) bool {
		return strings.HasPrefix(p.Reason, gobraReason+feContractSite+":") || p.Reason == feCallReason && p.Position != call
	})
	r.points = r.points[:first+len(kept)]
}

// call runs a call of a function that is not pure and hands on the state after it,
// with the variables of the caller, and the results.
func (l feLowered) call(r *jumpRun, x *ast.CallExpr, n *feEntity, s jumpState, next func(jumpState, []any)) {
	site := r.site
	defer func() { r.site = site }()
	r.site = "" // Gobra's id for an argument without a value is not known
	if n.ofInterface() {
		// Viper asks whether the call ends before anything about the call itself, so
		// also before Through asks whether the receiver is nil. The state of the callee
		// is not needed: no measure is compared, since a way back is refused.
		var ok bool
		if s, ok = l.ends(r, x, n, s); !ok {
			return
		}
	}
	in, ok := l.bound(r, x, n, s)
	if !ok {
		return
	}
	if !n.ofInterface() { // else Through has added what the call relies on
		r.deps[l.c.functionName(n.fn)] = true
		if in, ok = l.ends(r, x, n, in); !ok {
			return
		}
	}
	at := r.at(x.Pos())
	r.site = feContractSite
	pre := in
	read := in // values are those before the call
	for _, q := range n.spec.clauses {
		if q.kind != "requires" && q.kind != "preserves" {
			continue
		}
		read.facts = in.facts
		points := len(r.points)
		out, ok, own := l.exhale(r, q.expr, read, in, feCallReason, at)
		if !own {
			out, ok = r.check(in, r.bool(q.expr, read), feCallReason, at)
		}
		r.demandsOnly(points, at)
		if in = out; !ok || r.err != nil {
			return
		}
	}
	var results []any
	i := 0
	feParams(n.fn.Type.Results, func(f *ast.Field, id *ast.Ident) {
		if r.err != nil {
			return
		}
		name := feFieldName(id, "result", i)
		i++
		if in, ok = l.fresh(r, name, f.Type, in); !ok {
			r.stop(r.fail(x.Pos(), "a result of type %s", l.c.typeOf(f.Type)))
			return
		}
		results = append(results, in.variable(name))
	})
	// Whether ensures has a value is checked with the callee, see contract.
	points := len(r.points)
	r.from(pre, func() {
		for _, q := range n.spec.clauses {
			if r.err == nil && (q.kind == "ensures" || q.kind == "preserves") {
				in = l.knows(r, q.expr, in)
			}
		}
	})
	r.points = r.points[:points]
	if r.err != nil || in.impossible() {
		return
	}
	r.site = site
	s.facts, s.stores = in.facts, in.stores
	next(s, results)
}

// variable is the value of a variable, or nil.
func (s jumpState) variable(name string) any {
	if v, ok := s.ints[name]; ok {
		return v
	}
	if v, ok := s.bools[name]; ok {
		return v
	}
	if v, ok := s.values[name]; ok {
		return v
	}
	return nil
}

// impossible reports whether the last fact is false, so that no execution is here.
func (s jumpState) impossible() bool {
	n := len(s.facts)
	return n != 0 && s.facts[n-1].op == "false"
}

// ends checks that a function that promises to end still does after this call
// (docs/parity-lanes/flow/SEMANTICS.md, Recursion). in has the parameters of the
// callee.
func (l feLowered) ends(r *jumpRun, x *ast.CallExpr, n *feEntity, in jumpState) (jumpState, bool) {
	if l.fn == nil || len(l.c.f.specs[l.fn].measures) == 0 {
		return in, true
	}
	mine := l.c.f.specs[l.fn].measures[0]
	if mine.wildcard && mine.cond == nil && len(l.c.f.specs[l.fn].measures) == 1 {
		// decreases _ is assumed: Viper asks only a caller with a tuple
		// (MethodCheck.scala:108 and 138). With a condition, or beside other measures,
		// clauses and the checker have refused the function.
		return in, true
	}
	goal := sliceFalse
	if len(n.spec.measures) != 0 {
		its := n.spec.measures[0]
		if mine.wildcard || its.wildcard || mine.cond != nil || its.cond != nil {
			r.stop(r.fail(x.Pos(), "a call between functions with this kind of termination measure"))
			return in, false
		}
		if n.ofInterface() {
			for _, m := range l.c.implementations(n) {
				if m.fn == l.fn || l.c.reaches(m.fn, l.fn, false) {
					r.stop(r.fail(x.Pos(), "a call through an interface that may lead back to a function that promises to end"))
					return in, false
				}
			}
		}
		if !l.c.reaches(n.fn, l.fn, false) {
			goal = sliceTrue
		} else {
			var ok bool
			if goal, ok = l.smaller(r, x, mine, its, in); !ok {
				return in, false
			}
		}
	}
	return r.check(in, goal, gobraReason+"function_termination_error", r.at(x.Pos()))
}

// smaller compares the measure of a callee, whose parameters are in in, with the one
// that this function has at its entry. The first element that differs has to be
// smaller, from a bound of zero (createExp in Silver's DecreasesCheck.scala). If all
// that both have are equal, the constant that Gobra appends to each tuple is next: it is
// not smaller than itself and does not compare with an integer.
func (l feLowered) smaller(r *jumpRun, x *ast.CallExpr, mine, its feMeasure, in jumpState) (goal sliceBool, ok bool) {
	goal = sliceFalse
	same := sliceTrue
	for i := range min(len(mine.tuple), len(its.tuple)) {
		if feScalar(l.c.typeOf(mine.tuple[i])) != "int" || feScalar(l.c.typeOf(its.tuple[i])) != "int" {
			r.stop(r.fail(x.Pos(), "a termination measure that is not of integers"))
			return goal, false
		}
		before, now := r.int(mine.tuple[i], r.entry), r.int(its.tuple[i], in)
		goal = sliceAny(goal, sliceAll(same, sliceRel("lt", now, before), sliceRel("ge", before, sliceNum(0))))
		same = sliceAll(same, sliceRel("eq", now, before))
	}
	return goal, r.err == nil
}

// feOneValue is the one value that a statement evaluates, and the names that it is
// given to: none for an expression alone.
func feOneValue(st ast.Stmt) (e ast.Expr, names []*ast.Ident, ok bool) {
	switch x := st.(type) {
	case *ast.ExprStmt:
		return x.X, nil, true
	case *ast.AssignStmt:
		if len(x.Rhs) != 1 || x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
			return nil, nil, false
		}
		for _, to := range x.Lhs {
			id, name := feUnparen(to).(*ast.Ident)
			if !name {
				return nil, nil, false
			}
			names = append(names, id)
		}
		return x.Rhs[0], names, true
	case *ast.DeclStmt:
		d, is := x.Decl.(*ast.GenDecl)
		if !is || len(d.Specs) != 1 {
			return nil, nil, false
		}
		v, is := d.Specs[0].(*ast.ValueSpec)
		if !is || len(v.Values) != 1 {
			return nil, nil, false
		}
		return v.Values[0], v.Names, true
	}
	return nil, nil, false
}

// variableType is the type of a variable, also of one that the rewriting made.
func (c *feCheck) variableType(id *ast.Ident) *feType {
	if v := c.uses[id]; v != nil {
		return v.typ
	}
	return c.typeOf(id)
}

// callStatement runs a statement that is a call, or that gives the results of one
// call to variables. own is false for any other statement.
func (l feLowered) callStatement(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) (own bool) {
	e, names, ok := feOneValue(st)
	if !ok {
		return false
	}
	x, n, _ := l.called(e)
	if n == nil {
		return false
	}
	if n.spec.pure {
		if _, alone := st.(*ast.ExprStmt); !alone {
			return false // its value is one like any other
		}
		r.site = "" // as for a call that is not pure
		if r.value(e, s); r.err == nil {
			next(s)
		}
		return true
	}
	if to, ok := r.resolved(x).(feTargets); ok && names == nil {
		names = to
	}
	types := l.c.resultsOf(n)
	if names != nil && len(names) != len(types) {
		r.stop(r.fail(st.Pos(), "%d results for %d variables", len(types), len(names)))
		return true
	}
	for _, id := range names {
		if id.Name == "_" {
			continue
		}
		if l.c.memory(id) != "" {
			r.stop(r.fail(st.Pos(), "a result that is given to the shared variable %s", id.Name))
			return true
		}
	}
	l.call(r, x, n, s, func(s jumpState, results []any) {
		for i, id := range names {
			if id.Name == "_" {
				continue
			}
			var ok bool
			v := r.converted(results[i], types[i], l.c.variableType(id), st.Pos())
			if s, ok = r.set(s, id.Name, v, id.Pos()); !ok {
				return
			}
		}
		next(s)
	})
	return true
}

// resultsOf are the types of the results of a function.
func (c *feCheck) resultsOf(n *feEntity) (out []*feType) {
	feParams(n.fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { out = append(out, c.typeOf(f.Type)) })
	return out
}

// ---- pure functions

// silently runs f and drops the points that it records. What f evaluates has a
// value whenever the function that it is part of is proved, and the run depends on
// that function.
func (r *jumpRun) silently(f func() any) any {
	points, site := len(r.points), r.site
	r.site = feContractSite
	v := f()
	r.points, r.site = r.points[:points], site
	return v
}

// inductive reports whether a recursive pure function can be proved by induction over
// its measure: it calls itself directly, in its body only and not under a quantifier or
// in a match, where the check of an inner call could be lost; nothing else that it uses
// leads back to it; and it has one measure without a condition.
func (c *feCheck) inductive(fn *ast.FuncDecl) bool {
	spec := c.f.specs[fn]
	if fn.Body == nil || len(spec.measures) != 1 || spec.measures[0].wildcard || spec.measures[0].cond != nil {
		return false
	}
	var used []ast.Expr
	for _, q := range spec.clauses {
		used = append(used, q.expr)
	}
	for _, e := range append(used, spec.measures[0].tuple...) {
		for _, n := range c.calls(e, true) {
			if n.fn == fn || c.reaches(n.fn, fn, true) {
				return false
			}
		}
	}
	for _, n := range c.calls(fn.Body, true) {
		if n.fn != fn && c.reaches(n.fn, fn, true) {
			return false
		}
	}
	ok := true
	c.f.feWalk(fn.Body, func(n ast.Node) bool {
		if x, form := n.(*feForm); form && (x.Op == "forall" || x.Op == "exists" || x.Op == "match" || x.Op == "func") {
			for _, inner := range c.calls(x, true) {
				ok = ok && inner.fn != fn
			}
		}
		return ok
	})
	return ok
}

func (l feLowered) pureCall(r *jumpRun, x *ast.CallExpr, n *feEntity, revealed bool, s jumpState) any {
	c := l.c
	if own, ok := n.data.(interface {
		call(r *jumpRun, x *ast.CallExpr, s jumpState) any
	}); ok {
		return own.call(r, x, s) // a function that a lane declared, such as one of a domain
	}
	types := c.resultsOf(n)
	kind := ""
	if len(types) == 1 {
		kind = feScalar(types[0])
	}
	refuse := func(what string) any { return l.stop(r, x, what, kind) }
	if len(types) != 1 {
		return refuse("a pure function without one result")
	}
	if n.ofInterface() {
		return refuse("a pure method of an interface")
	}
	recursive := c.reaches(n.fn, n.fn, true)
	if recursive && !c.inductive(n.fn) {
		return refuse("a call of a pure function with this kind of recursion")
	}
	itself := recursive && n.fn == l.fn
	if l.fn != nil && c.f.specs[l.fn].pure && len(c.f.specs[l.fn].measures) != 0 && len(n.spec.measures) == 0 {
		return refuse("a call of a function that may not end, in a pure one that does")
	}
	in, ok := l.bound(r, x, n, s)
	if !ok {
		return refuse("this call")
	}
	needs, reads := sliceTrue, false
	if itself {
		// No dependency: what is used of the function here is the induction hypothesis,
		// for a smaller measure, and this point is what makes it smaller.
		goal, ok := l.smaller(r, x, c.f.specs[l.fn].measures[0], n.spec.measures[0], in)
		if !ok {
			return refuse("this measure")
		}
		in, _ = r.check(in, goal, gobraReason+"pure_function_termination_error", r.at(x.Pos()))
		needs = goal
	} else {
		r.deps[c.functionName(n.fn)] = true
	}
	held := in.stores // what is left while the clauses are checked; the call takes nothing
	for _, q := range n.spec.clauses {
		if q.kind != "requires" {
			continue
		}
		if feScalar(c.typeOf(q.expr)) != "bool" {
			reads = true
			out, site, points := in, r.site, len(r.points)
			out.stores, r.site = held, feContractSite
			out, _, own := l.exhale(r, q.expr, in, out, feCallReason, r.at(x.Pos()))
			r.site = site
			if !own || r.err != nil {
				return refuse("this requires of a pure function")
			}
			r.demandsOnly(points, r.at(x.Pos()))
			held, in.facts = out.stores, out.facts
			continue
		}
		goal, _ := r.silently(func() any { return r.bool(q.expr, in) }).(sliceBool)
		if r.err != nil {
			return refuse("this call")
		}
		in, _ = r.check(in, goal, feCallReason, r.at(x.Pos()))
		needs = sliceAll(needs, goal)
	}
	var result ast.Expr
	if n.fn.Body != nil && (!n.spec.opaque || revealed) {
		for _, st := range n.fn.Body.List {
			if ret, ok := st.(*ast.ReturnStmt); ok && len(ret.Results) == 1 {
				result = ret.Results[0]
			}
		}
		if result == nil || recursive && !l.fits(result, types[0]) {
			return refuse("a pure function with this body")
		}
		if !recursive {
			return r.silently(func() any {
				var v any
				r.from(in, func() { v = r.value(result, in) })
				if !l.fits(result, types[0]) {
					v = r.converted(v, c.typeOf(result), types[0], result.Pos())
				}
				return v
			})
		}
	}
	if reads {
		// Its value depends on the memory that it reads, not on the arguments alone.
		return refuse("a pure function that reads memory and has no visible body")
	}
	// The value is a function of the arguments. What ensures says of it holds only
	// where requires does.
	b := r.logic()
	var args []*logic.Term
	var sorts []*logic.Sort
	i, bad := 0, false
	argument := func(id *ast.Ident, unnamed string) {
		t := r.feTerm(in.variable(feFieldName(id, unnamed, i)))
		if i++; t == nil {
			bad = true
			return
		}
		args, sorts = append(args, t), append(sorts, t.Sort())
	}
	feParams(n.fn.Recv, func(_ *ast.Field, id *ast.Ident) { argument(id, "receiver") })
	i = 0
	feParams(n.fn.Type.Params, func(_ *ast.Field, id *ast.Ident) { argument(id, "parameter") })
	if bad || kind == "" {
		return refuse("a pure function without a visible body over these types")
	}
	// A Boolean result is the integer 1.
	name := "function " + c.functionName(n.fn)
	value := r.terms.fresh(name)
	app := b.Const(name, logic.IntSort())
	if len(args) != 0 {
		app = b.Apply(b.Func(name, sorts, logic.IntSort()), args...)
	}
	var v any = value
	if kind == "bool" {
		v = sliceRel("eq", value, sliceNum(1))
	}
	atom := value.names()[0]
	r.meaning[atom] = termBool(b.Eq(r.intTerm(value), app))
	feParams(n.fn.Type.Results, func(_ *ast.Field, id *ast.Ident) {
		in = in.with(feFieldName(id, "result", 0), v)
	})
	says := sliceTrue
	r.from(in, func() {
		for _, q := range n.spec.clauses {
			if q.kind == "ensures" && r.err == nil {
				more, _ := r.silently(func() any { return r.bool(q.expr, in) }).(sliceBool)
				says = sliceAll(says, more)
			}
		}
	})
	if r.err != nil {
		return refuse("this call")
	}
	if recursive && result != nil {
		// The body is put in once, and not for a call inside it. While the function
		// itself is checked it is not put in at all.
		r.incomplete(name)
		if !itself && !l.within[n.fn] {
			inner := l
			inner.within = maps.Clone(l.within)
			if inner.within == nil {
				inner.within = map[*ast.FuncDecl]bool{}
			}
			inner.within[n.fn] = true
			r.lowering = inner
			is := r.silently(func() any {
				var body any
				r.from(in, func() { body = r.value(result, in) })
				return body
			})
			r.lowering = l
			switch is := is.(type) {
			case sliceInt:
				if kind != "int" || r.err != nil {
					return refuse("this body")
				}
				says = sliceAll(says, sliceRel("eq", value, is))
			case sliceBool:
				b, isBool := v.(sliceBool)
				if !isBool || r.err != nil {
					return refuse("this body")
				}
				says = sliceAll(says, sliceAny(sliceAll(b, is), sliceAll(sliceNot(b), sliceNot(is))))
			default:
				return refuse("this body")
			}
		}
	}
	r.meaning[atom] = sliceAll(r.meaning[atom], sliceImplies(needs, says))
	return v
}

// feTerm is the term of a value, or nil if it has none.
func (r *jumpRun) feTerm(v any) *logic.Term {
	switch v := v.(type) {
	case sliceInt:
		return r.intTerm(v)
	case sliceBool:
		return r.boolTerm(v)
	case interface{ term(*jumpRun) *logic.Term }:
		return v.term(r)
	}
	return nil
}

// ---- contracts by themselves

// contract checks that the contract of a function has a meaning, from any
// parameters and any results, as Gobra does for each function, also for one without
// a body. The result is the state in which the function starts.
func (l feLowered) contract(r *jumpRun, fn *ast.FuncDecl) (entry jumpState, err error) {
	s := l.entry(r, jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}})
	r.site = feContractSite
	unknown := func(list *ast.FieldList, unnamed string) {
		i := 0
		feParams(list, func(f *ast.Field, id *ast.Ident) {
			var ok bool
			if s, ok = l.fresh(r, feFieldName(id, unnamed, i), f.Type, s); !ok && r.err == nil {
				r.stop(r.fail(f.Pos(), "a parameter or result of type %s", l.c.typeOf(f.Type)))
			}
			i++
		})
	}
	// The receiver is the first parameter, see withReceiver.
	unknown(fn.Type.Params, "parameter")
	says := func(kinds ...string) {
		for _, q := range l.c.f.specs[fn].clauses {
			for _, k := range kinds {
				if q.kind == k && r.err == nil && !s.impossible() {
					s = l.knows(r, q.expr, s)
				}
			}
		}
	}
	says("requires", "preserves")
	entry = s
	if !l.c.f.specs[fn].pure { // a pure function still has what requires says
		stores := map[string]jumpStore{}
		for lane, store := range s.stores {
			stores[lane] = store.empty()
		}
		s.stores = stores
	}
	unknown(fn.Type.Results, "result")
	r.from(entry, func() { says("ensures", "preserves") })
	return entry, r.err
}

// withReceiver is fn with its receiver as the first parameter, for the executor. A
// function without one is returned as it is.
func (c *feCheck) withReceiver(fn *ast.FuncDecl) *ast.FuncDecl {
	if fn.Recv == nil {
		return fn
	}
	out, typ, recv := *fn, *fn.Type, *fn.Recv.List[0]
	if len(recv.Names) == 0 || recv.Names[0].Name == "_" {
		recv.Names = []*ast.Ident{{NamePos: recv.Pos(), Name: "$receiver0"}}
	}
	params := &ast.FieldList{List: []*ast.Field{&recv}}
	if fn.Type.Params != nil {
		params.List = append(params.List, fn.Type.Params.List...)
	}
	typ.Params = params
	out.Recv, out.Type = nil, &typ
	c.f.specs[&out] = c.f.specs[fn]
	return &out
}
