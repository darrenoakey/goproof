package front

import (
	"go/ast"
	"strings"
)

// go f(a): the caller gives up what f requires and gets nothing back, not even the
// knowledge of what f ensures. docs/parity-lanes/abstraction/GO.md has the rules.

const absGoWhy = "go_call_precondition_error"

func init() {
	feAddLowering("abstraction", feLowering{
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){"stmt:go": absGoCall},
		// It assigns no variable: a callee has values, and what it shares is memory.
		Writes: map[string]func(*feCheck, ast.Stmt) ([]string, bool){
			"stmt:go": func(c *feCheck, st ast.Stmt) ([]string, bool) {
				x, ok := st.(*ast.GoStmt)
				return nil, ok && c.callee(x.Call) != nil
			},
		},
	})
}

func absGoCall(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	x, isCall := st.(*ast.GoStmt)
	l, ok := r.lowering.(feLowered)
	if !ok || !isCall {
		r.stop(r.fail(st.Pos(), "this go statement"))
		return
	}
	n := l.c.callee(x.Call)
	switch {
	case n == nil || n.spec == nil || feExprStem(x.Call) != "call":
		r.stop(r.fail(st.Pos(), "a go statement with something other than a declared function or method"))
		return
	case n.ofInterface():
		// Gobra does not ask whether the receiver is nil, and Go panics if it is. A
		// built-in method of a channel comes here too.
		r.stop(r.fail(st.Pos(), "a method of an interface or a channel in a go statement"))
		return
	case l.fn == nil || absLeadsBack(l.c, n, l.fn):
		r.stop(r.fail(st.Pos(), "a go statement that leads back to its function, in a file with termination measures"))
		return
	}

	site := r.site
	defer func() { r.site = site }()
	// Gobra evaluates an argument only where a clause uses it, so one that needs a
	// condition may have none there: r.site covers the conditions that depend on it,
	// and the count those of a pure call, a type assertion or a comparison.
	r.site = ""
	points := len(r.points)
	in, ok := l.bound(r, x.Call, n, s)
	if len(r.points) > points && r.err == nil {
		r.stop(r.fail(st.Pos(), "an argument of a go statement that has a value only under a condition"))
	}
	if !ok || r.err != nil {
		return
	}
	// The contract gets its meaning from the callee's own check.
	r.deps[l.c.functionName(n.fn)] = true
	r.site = feContractSite
	at, read := r.at(st.Pos()), in // values are those before the statement
	for _, q := range n.spec.clauses {
		if q.kind != "requires" && q.kind != "preserves" {
			continue
		}
		read.facts = in.facts
		first := len(r.points)
		out, held, own := l.exhale(r, q.expr, read, in, feCallReason, at)
		if !own {
			out, held = r.check(in, r.bool(q.expr, read), feCallReason, at)
		}
		r.demandsOnly(first, at)
		absGoReasons(r, first)
		if in = out; !held || r.err != nil {
			return
		}
	}
	if in.impossible() {
		return
	}
	s.facts, s.stores = in.facts, in.stores
	r.site = site // what follows has its own
	next(s)
}

// absGoReasons gives the points since first the one error that Gobra has for a go
// statement. Any other kind of point stops the run, since its error is not known.
func absGoReasons(r *jumpRun, first int) {
	const site = "precondition_error"
	for i := first; i < len(r.points); i++ {
		p := &r.points[i]
		if p.Reason != feCallReason && !strings.HasPrefix(p.Reason, gobraReason+site+":") {
			r.stop(unsupported(p.Position, "a go statement with a condition of another kind"))
			return
		}
		p.Reason = failure(site, absGoWhy)
	}
}

// absLeadsBack reports whether starting n may run fn again while some function of
// the file has a termination measure. A go statement is no call for Viper's
// termination check, but the core's search for cycles takes it for one, and would
// ask for a smaller measure where Gobra does not.
func absLeadsBack(c *feCheck, n *feEntity, fn *ast.FuncDecl) bool {
	if n.fn != fn && !c.reaches(n.fn, fn, false) {
		return false
	}
	for _, d := range c.f.file.Decls {
		if f, ok := d.(*ast.FuncDecl); ok && c.f.specs[f] != nil && len(c.f.specs[f].measures) != 0 {
			return true
		}
	}
	return false
}
