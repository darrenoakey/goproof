package front

import (
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// flowPrefix starts the names that the rewriting makes up in the package lane.
// The loader refuses a file with such a name.
const flowPrefix = "goproof_"

// flowPkg is the tree of a function of the package lane, whose names and types
// raw_package_check.go has checked.
type flowPkg struct{ q *pkgFunc }

func (t flowPkg) walk(n ast.Node, visit func(ast.Node) bool) bool {
	ast.Inspect(n, func(n ast.Node) bool { return n != nil && visit(n) })
	return true // go/parser made the tree
}

func (t flowPkg) call(x *ast.CallExpr) (results int, runs, known bool) {
	callee := t.q.calleeOf(x)
	if callee == nil {
		return 0, false, false
	}
	return len(callee.results), true, true
}

// The package lane has int and bool only.
func (t flowPkg) makes(ast.Expr) bool                       { return false }
func (t flowPkg) fields(*ast.CompositeLit) ([]string, bool) { return nil, false }

func (t flowPkg) valueAndOK(ast.Expr) bool { return false }
func (t flowPkg) inMemory(*ast.Ident) bool { return false }

func (t flowPkg) holds(_, _ ast.Expr) bool { return true } // the kinds were checked

func (t flowPkg) declares(id *ast.Ident) bool { return t.q.declared[id] }

func (t flowPkg) stays(st ast.Stmt) bool {
	lane := t.q.file.lane
	_, ok := lane.asserts[lane.at(st.Pos()).Offset]
	_, assigns := st.(*ast.AssignStmt)
	return ok && assigns
}

func (t flowPkg) prefix() string                   { return flowPrefix }
func (t flowPkg) same(ast.Node, ast.Node)          {}
func (t flowPkg) typed(ast.Expr, ast.Expr)         {}
func (t flowPkg) condition(ast.Expr)               {}
func (t flowPkg) result(*ast.Ident, ast.Expr, int) {}

func (t flowPkg) targets(x *ast.CallExpr, names []*ast.Ident) {
	if t.q.targets == nil {
		t.q.targets = map[*ast.CallExpr][]*ast.Ident{}
	}
	t.q.targets[x] = names
}

// flowForms rewrites the body of q and types the result once more, so that a
// statement that was not rewritten completely is refused and not run.
func flowForms(q *pkgFunc) {
	body, refused := flowRewrite(flowPkg{q}, q.decl.Body, q.results)
	if refused != nil {
		q.refuse(refused.at, refused.what)
		return
	}
	lane := q.file.lane
	lane.names = q
	defer func() { lane.names = nil }()
	total := false
	for _, k := range q.spec {
		if k.kind == "decreases" {
			if total || len(k.parts) > 1 {
				q.refuse(q.decl.Pos(), "a termination measure that is not one int")
				return
			}
			total = true
		}
		scope := jumpScope(q.kinds)
		if k.kind != "ensures" {
			scope = q.entryKinds()
		}
		if err := lane.checkClause(k, scope); err != nil {
			q.refuse(q.decl.Pos(), "a "+k.kind+" clause outside the fragment")
			return
		}
	}
	f := &flowTyper{q: q, lane: lane, total: total}
	f.block(body.List, maps.Clone(q.kinds))
	if len(lane.issues) != 0 { // flowJumps has found every type error of this kind
		lane.issues = nil
		q.refuse(q.decl.Pos(), "a jump that is not understood")
	}
	q.body = body
	flowEach(body, func(x *ast.CallExpr) { q.calls = append(q.calls, q.calleeOf(x)) })
}

func flowEach(n ast.Node, visit func(*ast.CallExpr)) {
	ast.Inspect(n, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok {
			visit(x)
		}
		return true
	})
}

// entryKinds are the kinds of the parameters.
func (q *pkgFunc) entryKinds() jumpScope {
	out := jumpScope{}
	for _, n := range q.params {
		out[n] = q.kinds[n]
	}
	return out
}

// flowTyper types the rewritten statements. The jump lane types the simple ones.
type flowTyper struct {
	q     *pkgFunc
	lane  *jumpLane
	total bool
}

func (f *flowTyper) refuse(n ast.Node, what string) { f.q.refuse(n.Pos(), what) }

func (f *flowTyper) block(list []ast.Stmt, scope jumpScope) {
	for _, st := range list {
		if f.statement(st, scope); f.q.outside != "" {
			return
		}
	}
}

func (f *flowTyper) is(e ast.Expr, kind string, scope jumpScope) {
	if got, err := f.lane.kind(e, scope); err != nil || got != kind {
		f.refuse(e, "an expression outside the fragment")
	}
}

func (f *flowTyper) statement(st ast.Stmt, scope jumpScope) {
	switch x := st.(type) {
	case *ast.BranchStmt: // see flowJumps
	case *ast.BlockStmt:
		f.block(x.List, maps.Clone(scope))
	case *ast.LabeledStmt:
		if !gobraIdentifier(x.Label.Name) {
			f.refuse(st, "a label with a reserved name")
			return
		}
		f.statement(x.Stmt, scope)
	case *ast.ReturnStmt:
		if n := len(x.Results); n != 0 && n != len(f.q.results) {
			f.refuse(st, "a return with another number of values")
			return
		}
		for i, e := range x.Results {
			f.is(e, f.q.kinds[f.q.results[i]], scope)
		}
	case *ast.ExprStmt:
		call, ok := x.X.(*ast.CallExpr)
		callee := (*pkgFunc)(nil)
		if ok {
			callee = f.q.calleeOf(call)
		}
		if callee == nil || len(call.Args) != len(callee.params) {
			f.refuse(st, "an expression that is used as a statement")
			return
		}
		for i, id := range f.q.targets[call] {
			scope[id.Name] = callee.kinds[callee.results[i]]
		}
	case *ast.IfStmt:
		if x.Init != nil {
			f.refuse(st, "an if statement with an initializer")
			return
		}
		f.is(x.Cond, "bool", scope)
		f.block(x.Body.List, maps.Clone(scope))
		if x.Else != nil {
			f.statement(x.Else, maps.Clone(scope))
		}
	case *ast.ForStmt:
		f.loop(x, maps.Clone(scope))
	default:
		if err := f.lane.checkStatement(st, scope, nil, f.total, ""); err != nil {
			f.refuse(st, "a statement outside the fragment")
		}
	}
}

func (f *flowTyper) loop(x *ast.ForStmt, scope jumpScope) {
	if x.Init != nil {
		f.statement(x.Init, scope)
	}
	if x.Cond != nil {
		f.is(x.Cond, "bool", scope)
	}
	measures := 0
	for _, k := range f.lane.loops[f.lane.at(x.Pos()).Offset] {
		if k.kind == "decreases" {
			if measures++; measures > 1 || len(k.parts) != 1 {
				f.refuse(x, "a loop measure that is not one int")
				return
			}
		}
		if err := f.lane.checkClause(k, scope); err != nil {
			f.refuse(x, "a loop clause outside the fragment")
			return
		}
	}
	if f.total && measures == 0 {
		f.refuse(x, "a loop without a measure in a function with decreases")
		return
	}
	if x.Post != nil {
		f.statement(x.Post, maps.Clone(scope))
	}
	f.block(x.Body.List, maps.Clone(scope))
}

// ---- jumps

// flowJumps reports the jumps and labels of q that are type errors in Gobra. A
// jump that Go allows and Gobra does not, or the other way round, is refused.
func flowJumps(q *pkgFunc) (issues []RawTypeDiagnostic) {
	lane := q.file.lane
	report := func(at token.Pos, what string) {
		issues = append(issues, RawTypeDiagnostic{lane.at(at), what})
	}
	labels := map[string][]token.Pos{}
	type around struct {
		loop  bool // else a switch, or another statement with a label
		label string
	}
	var walk func(st ast.Stmt, label string, in []around)
	list := func(l []ast.Stmt, in []around) {
		for _, st := range l {
			walk(st, "", in)
		}
	}
	walk = func(st ast.Stmt, label string, in []around) {
		in = slices.Clip(in)
		switch x := st.(type) {
		case *ast.LabeledStmt:
			labels[x.Label.Name] = append(labels[x.Label.Name], x.Pos())
			walk(x.Stmt, x.Label.Name, in)
		case *ast.BlockStmt:
			list(x.List, append(in, around{false, label}))
		case *ast.IfStmt:
			in = append(in, around{false, label})
			list(x.Body.List, in)
			if x.Else != nil {
				walk(x.Else, "", in)
			}
		case *ast.ForStmt:
			list(x.Body.List, append(in, around{true, label}))
		case *ast.SwitchStmt:
			for _, c := range x.Body.List {
				list(c.(*ast.CaseClause).Body, append(in, around{false, label}))
			}
		case *ast.BranchStmt:
			if x.Tok != token.BREAK && x.Tok != token.CONTINUE {
				q.refuse(x.Pos(), "the jump "+x.Tok.String())
				return
			}
			loop, other := false, false
			for _, a := range in {
				if x.Label == nil || a.label == x.Label.Name {
					loop, other = loop || a.loop, other || !a.loop
				}
			}
			switch {
			case loop:
			case x.Label != nil && other:
				q.refuse(x.Pos(), "a jump to a label that is not one of a loop")
			case x.Label != nil:
				report(x.Pos(), "label "+x.Label.Name+" does not name an enclosing loop")
			default:
				if x.Tok == token.BREAK && flowInSwitch(q.decl.Body, x) {
					q.refuse(x.Pos(), "a break that leaves a switch in Go and is an error in Gobra")
					return
				}
				report(x.Pos(), x.Tok.String()+" is not in a loop")
			}
		}
	}
	list(q.decl.Body.List, nil)
	for name, places := range labels {
		if len(places) > 1 {
			for _, p := range places {
				report(p, "label "+name+" is declared more than once")
			}
		}
	}
	return issues
}

// flowInSwitch reports whether a switch contains the jump.
func flowInSwitch(body *ast.BlockStmt, jump *ast.BranchStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if x, ok := n.(*ast.SwitchStmt); ok && x.Pos() <= jump.Pos() && jump.End() <= x.End() {
			found = true
		}
		return !found
	})
	return found
}

// ---- after every function of the package was checked

// flowSettle refuses every function that calls a refused one, until nothing
// changes. A cycle with a refused member is refused as a whole that way.
func flowSettle(p *pkgPackage) {
	for changed := true; changed; {
		changed = false
		for _, name := range slices.Sorted(maps.Keys(p.funcs)) {
			for _, q := range p.funcs[name] {
				for _, callee := range q.calls {
					if q.outside == "" && callee.outside != "" {
						q.refuse(q.decl.Pos(), "it calls "+callee.name+", which is outside the fragment")
						changed = true
					}
				}
			}
		}
	}
}

// refused is a function or a constant of p that is not modelled, if there is one.
func (p *pkgPackage) refused() (at token.Pos, what string, ok bool) {
	for _, name := range slices.Sorted(maps.Keys(p.consts)) {
		if c := p.consts[name]; c.bad {
			return c.pos, "constant " + name + ", whose value is not modelled", true
		}
	}
	for _, name := range slices.Sorted(maps.Keys(p.funcs)) {
		for _, q := range p.funcs[name] {
			if q.outside != "" {
				return q.outsideAt, name + ": " + q.outside, true
			}
		}
	}
	return token.NoPos, "", false
}
