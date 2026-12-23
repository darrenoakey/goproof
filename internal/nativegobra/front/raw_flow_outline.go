package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// An outline is a method of its own: its body is checked from what its requires
// says, and the code around it sees a call. docs/parity-lanes/flow/SEMANTICS.md.

func init() {
	feAddTyping("flow", feTyping{
		Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:outline": flowOutlineTyping},
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{"form:before": flowBeforeTyping},
	})
	feAddLowering("flow", feLowering{
		Stmts:     map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){"stmt:outline": flowOutlineCall},
		Writes:    map[string]func(*feCheck, ast.Stmt) ([]string, bool){"stmt:outline": flowOutlineWrites},
		Values:    map[string]func(*jumpRun, ast.Expr, jumpState) any{"form:before": flowBefore},
		Functions: flowOutlineFunctions,
	})
}

// flowOutlineTyping: StmtTyping.scala:185. The clauses and the body are checked.
func flowOutlineTyping(c *feCheck, _ *feScope, st ast.Stmt) {
	x := st.(*feStmt)
	spec := c.f.specs[x]
	if spec.pure {
		c.report(x.Pos(), "pure outline statements are not supported")
	}
	if spec.atomic {
		c.report(x.Pos(), "outline statements cannot be marked as atomic")
	}
	if spec.opensInv {
		c.report(x.Pos(), "outline statements cannot be marked with opensInvariants")
	}
	if spec.trusted || spec.backend || spec.mayInit {
		c.refuse(x.Pos(), "an outline that is trusted or has other annotations")
	}
	c.f.feWalk(x, func(n ast.Node) bool {
		switch n := n.(type) {
		case *feForm:
			if n.Op == "old" {
				c.report(n.Pos(), "outline statements must not contain old expressions, use a before expression instead")
			}
		case *ast.DeferStmt:
			c.report(n.Pos(), "outline statements are not allowed to contain defer statements")
		case *ast.ReturnStmt:
			c.report(n.Pos(), "outline statements must not contain return statements")
		case *feStmt:
			if n.Op == "defer" {
				c.report(n.Pos(), "outline statements are not allowed to contain defer statements")
			}
		}
		return true
	})
	for _, st := range x.Body {
		c.f.feWalk(st, func(n ast.Node) bool {
			if f, ok := n.(*feForm); ok && f.Op == "before" {
				// There its variables have their present values, unlike in ensures.
				c.refuse(f.Pos(), "before in the body of an outline")
			}
			inner, ok := n.(*feStmt)
			return !ok || inner.Op != "outline" // it looks at its own body
		})
	}
	for _, m := range spec.measures {
		if m.wildcard || m.cond != nil || len(m.tuple) != 0 {
			c.refuse(m.pos, "a termination measure of an outline that is not a bare decreases")
		}
	}
	if len(spec.measures) != 0 {
		c.outlineEnds(x)
	}
}

// outlineEnds refuses an outline that promises to end if its body has something
// that would have to be checked for it.
func (c *feCheck) outlineEnds(x *feStmt) {
	for _, st := range x.Body {
		c.f.feWalk(st, func(n ast.Node) bool {
			ends := true
			switch n := n.(type) {
			case *ast.CallExpr:
				if feExprStem(n) == "call" && !c.asType[feUnparen(n.Fun)] && c.predicate(n) == nil {
					f := c.callee(n)
					ends = f != nil && f.spec != nil && f.spec.pure
				}
			case *ast.ForStmt, *ast.RangeStmt:
				ends = c.f.specs[n] != nil && len(c.f.specs[n].measures) != 0
			case *feStmt:
				ends = n.Op != "outline" || len(c.f.specs[n].measures) != 0
			case *ast.GoStmt, *ast.SelectStmt:
				ends = false
			}
			if !ends {
				c.refuse(n.Pos(), "a call or a loop without a measure in an outline with decreases")
			}
			return true
		})
	}
}

// flowBeforeTyping: GhostExprTyping.scala:39 and GhostMiscTyping.scala:221.
func flowBeforeTyping(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	if c.pre {
		c.report(e.Pos(), "old not permitted in precondition")
		return feInvalid
	}
	inside := false
	if sc.fn != nil {
		c.f.feWalk(sc.fn, func(n ast.Node) bool {
			if st, ok := n.(*feStmt); ok && st.Op == "outline" && !inside {
				c.f.feWalk(st, func(n ast.Node) bool { inside = inside || n == ast.Node(x); return !inside })
			}
			return !inside
		})
	}
	if !inside {
		c.report(e.Pos(), "before expressions can only be used inside outline statements")
		return feInvalid
	}
	if !c.pure(x.Args[0], false) {
		c.report(e.Pos(), "expected a pure expression")
		return feInvalid
	}
	return c.typeOf(x.Args[0])
}

// flowBefore reads its operand where the outline starts, variables included. Only
// ensures of an outline gets here, and r.entry is that state then. Bound variables
// are not in it and keep their values.
func flowBefore(r *jumpRun, e ast.Expr, s jumpState) any {
	s.ints, s.bools, s.values = maps.Clone(s.ints), maps.Clone(s.bools), maps.Clone(s.values)
	maps.Copy(s.ints, r.entry.ints)
	maps.Copy(s.bools, r.entry.bools)
	maps.Copy(s.values, r.entry.values)
	s.stores = r.entry.stores
	return r.value(e.(*feForm).Args[0], s)
}

// flowVariables are the variables of the function that x mentions, by name.
func flowVariables(c *feCheck, x *feStmt) map[string]*feEntity {
	out := map[string]*feEntity{}
	c.f.feWalk(x, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id.Name != "_" {
			if v := c.uses[id]; v != nil && v.variable() && v.kind != "bound" {
				out[id.Name] = v
			}
		}
		return true
	})
	return out
}

// flowUnset gives variables any value of their types.
func flowUnset(r *jumpRun, c *feCheck, vars map[string]*feEntity, names []string, at token.Pos, s jumpState) (jumpState, bool) {
	for _, name := range names {
		v := vars[name]
		if v.shared {
			r.stop(r.fail(at, "an outline that uses the shared variable %s", name))
			return s, false
		}
		id := &ast.Ident{NamePos: at, Name: name}
		c.types[id] = v.typ
		out, own := r.lowering.fresh(r, name, id, s)
		if !own && r.err == nil {
			r.stop(r.fail(at, "any value of the type of %s", name))
		}
		if s = out; r.err != nil {
			return s, false
		}
	}
	return s, true
}

// flowClauses are the clauses of an outline that are required or ensured.
func flowClauses(c *feCheck, x *feStmt, kind string, at token.Pos) (out []jumpClause) {
	for _, q := range c.f.specs[x].clauses {
		if q.kind == kind || q.kind == "preserves" {
			pos := q.pos
			if at.IsValid() {
				pos = at
			}
			out = append(out, jumpClause{kind: kind, pos: c.f.at(pos), parts: []ast.Expr{q.expr}})
		}
	}
	return out
}

func flowOutlineName(c *feCheck, x *feStmt) string {
	at := c.f.at(x.Pos())
	return fmt.Sprintf("%s.outline@%d:%d", c.f.file.Name.Name, at.Line, at.Column)
}

// flowOutlineWrites names what the body may assign and what it declares.
func flowOutlineWrites(c *feCheck, st ast.Stmt) (names []string, known bool) {
	known = true
	for _, st := range st.(*feStmt).Body {
		more, ok := feLowered{c: c}.writes(st)
		names, known = append(names, more...), known && ok
		c.f.feWalk(st, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ValueSpec:
				for _, id := range n.Names {
					names = append(names, id.Name)
				}
			case *feStmt:
				if n.Op == ":|" {
					names = append(names, n.Args[0].(*ast.Ident).Name)
				}
			}
			return true
		})
	}
	slices.Sort(names)
	return slices.Compact(names), known
}

// flowOutlineCall is the outline for the code around it.
func flowOutlineCall(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	x := st.(*feStmt)
	l, ok := r.lowering.(feLowered)
	if !ok {
		r.stop(r.fail(st.Pos(), "an outline"))
		return
	}
	c := l.c
	names, known := flowOutlineWrites(c, x)
	if !known {
		r.stop(r.fail(st.Pos(), "an outline that assigns to something that is not known"))
		return
	}
	r.deps[flowOutlineName(c, x)] = true
	// Only a tuple is a promise that is checked (MethodCheck.scala); _ is assumed.
	promises := func(m feMeasure) bool { return !m.wildcard }
	if l.fn != nil && slices.ContainsFunc(c.f.specs[l.fn].measures, promises) && len(c.f.specs[x].measures) == 0 {
		r.check(s, sliceFalse, gobraReason+"function_termination_error", r.at(x.Pos()))
		return
	}
	pre, points := s, len(r.points)
	for _, q := range flowClauses(c, x, "requires", x.Pos()) {
		if s, ok = r.demand(q, pre.stores, s, feCallReason); !ok {
			return
		}
	}
	vars := flowVariables(c, x)
	names = slices.DeleteFunc(names, func(name string) bool { return vars[name] == nil }) // made by the rewriting
	if s, ok = flowUnset(r, c, vars, names, x.Pos(), s); !ok {
		return
	}
	r.from(pre, func() {
		for _, q := range flowClauses(c, x, "ensures", token.NoPos) {
			s = r.assume(q, s)
		}
	})
	// That the clauses have a value is checked once, with the body, which the
	// function depends on.
	r.demandsOnly(points, r.at(x.Pos()))
	if r.err == nil && !s.impossible() {
		next(s)
	}
}

// flowOutlineFunctions checks the body of every outline. The bodies are those that
// flowSharedFunctions made, and the clauses of their loops are filed by then.
//
// None gets the CycleRule: a call in one does not check the measure of anything.
func flowOutlineFunctions(c *feCheck, run func() *jumpRun) (out []Function, err error) {
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		c.f.feWalk(fn.Body, func(n ast.Node) bool {
			if x, ok := n.(*feStmt); ok && x.Op == "outline" && err == nil {
				var f Function
				f, err = flowOutlineFunction(c, run(), x)
				out = append(out, f)
			}
			return err == nil
		})
	}
	return out, err
}

// flowOutlineEnsures checks that ensures has a value by itself, as Viper does for a
// method: after requires, for any values of what the body may assign, and with no more
// permissions than ensures itself has named so far. Only the points remain.
func flowOutlineEnsures(c *feCheck, r *jumpRun, x *feStmt, vars map[string]*feEntity, s jumpState) error {
	entry := s
	names, known := flowOutlineWrites(c, x)
	if !known {
		return unsupported(c.f.at(x.Pos()), "an outline that assigns to something that is not known")
	}
	names = slices.DeleteFunc(names, func(name string) bool { return vars[name] == nil })
	stores := make(map[string]jumpStore, len(s.stores))
	for lane, store := range s.stores {
		stores[lane] = store.empty()
	}
	s.stores = stores
	s, ok := flowUnset(r, c, vars, names, x.Pos(), s)
	if !ok {
		return r.err
	}
	r.from(entry, func() {
		for _, q := range flowClauses(c, x, "ensures", token.NoPos) {
			if r.err != nil || s.impossible() {
				return
			}
			s = r.assume(q, s)
		}
	})
	return r.err
}

func flowOutlineFunction(c *feCheck, r *jumpRun, x *feStmt) (Function, error) {
	f := Function{Name: flowOutlineName(c, x), Position: c.f.at(x.Pos()), Mathematical: true, PackageCalls: true}
	s := r.lowering.entry(r, jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}})
	vars := flowVariables(c, x)
	s, ok := flowUnset(r, c, vars, slices.Sorted(maps.Keys(vars)), x.Pos(), s)
	if !ok {
		return f, r.err
	}
	for _, q := range flowClauses(c, x, "requires", token.NoPos) {
		s = r.assume(q, s)
	}
	r.entry = s
	if err := flowOutlineEnsures(c, r, x, vars, s); err != nil {
		return f, err
	}
	r.block(x.Body, s, nil, func(end jumpState) {
		before := end.stores
		for _, q := range flowClauses(c, x, "ensures", token.NoPos) {
			if end, ok = r.demand(q, before, end, "loop function postcondition"); !ok {
				return
			}
		}
	})
	f, err := r.finish(f, r.entry)
	f.Dependencies = slices.Sorted(maps.Keys(r.deps))
	return f, err
}
