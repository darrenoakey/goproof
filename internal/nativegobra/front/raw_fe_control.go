package front

import (
	"go/ast"
	"go/token"
)

// Control flow and the statements of the specification language.

func (c *feCheck) ifs(sc *feScope, x *ast.IfStmt) bool {
	// The scope holds for the whole chain, as PIfStmt has it.
	c.open()
	defer c.close()
	var chain []*ast.IfStmt
	ok := true
	for s := x; s != nil; {
		chain = append(chain, s)
		if s.Init != nil {
			ok = c.statement(sc, s.Init) && ok
		}
		ok = feWorst(c.expr(sc, s.Cond, nil)) == nil && ok
		ok = c.block(sc, s.Body, true) && ok
		next, _ := s.Else.(*ast.IfStmt)
		if b, last := s.Else.(*ast.BlockStmt); last {
			ok = c.block(sc, b, true) && ok
		}
		s = next
	}
	if !ok {
		return false
	}
	for _, s := range chain {
		if t := c.typeOf(s.Cond); !feAssignable(t, feBool) {
			c.report(s.Pos(), "%s is not assignable to bool", t)
		}
	}
	return true
}

func (c *feCheck) loop(sc *feScope, x *ast.ForStmt) bool {
	label := c.pending
	c.pending = ""
	c.open()
	defer c.close()
	ok := true
	if x.Init != nil {
		ok = c.statement(sc, x.Init)
	}
	if x.Cond != nil {
		ok = feWorst(c.expr(sc, x.Cond, feInt)) == nil && ok
	}
	if x.Post != nil {
		ok = c.statement(sc, x.Post) && ok
	}
	spec := c.f.specs[x]
	ok = c.specification(sc, spec) && ok
	c.loops = append(c.loops, label)
	ok = c.block(sc, x.Body, true) && ok
	c.loops = c.loops[:len(c.loops)-1]
	if !ok {
		return false
	}
	for _, m := range spec.measures {
		if m.cond != nil {
			c.report(spec.pos, "termination measures of loops cannot be conditional")
		}
	}
	if x.Cond != nil && !feComparable(c.typeOf(x.Cond), feBool) {
		c.report(spec.pos, "%s is not comparable with bool", c.typeOf(x.Cond))
	}
	if c.ghost && len(spec.measures) == 0 {
		c.report(spec.pos, "loop occurring in ghost context does not have a termination measure")
	}
	return true
}

// resultTypes are the types of the results of the function around a node.
func (c *feCheck) resultTypes(sc *feScope) []*feType {
	var out []*feType
	feParams(sc.fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { out = append(out, c.typ(sc, f.Type)) })
	return out
}

func (c *feCheck) returns(sc *feScope, x *ast.ReturnStmt) bool {
	c.inside[x] = sc.fn
	want := c.resultTypes(sc)
	var got []*feType
	for i, e := range x.Results {
		var w *feType
		if i < len(want) {
			w = want[i]
		}
		got = append(got, c.expr(sc, e, w))
	}
	if feWorst(append(got, want...)...) != nil {
		return false
	}
	if len(got) != 0 && !feAssignableAll(got, want) {
		c.report(x.Pos(), "the values are not assignable to the results")
	}
	return true
}

func (c *feCheck) branch(x *ast.BranchStmt) bool {
	if x.Label == nil {
		if len(c.loops) == 0 {
			c.report(x.Pos(), "%s must be inside a loop", x.Tok)
		}
		return true
	}
	if !c.label(x.Label) {
		return false
	}
	for _, l := range c.loops {
		if l == x.Label.Name {
			return true
		}
	}
	c.report(x.Pos(), "%s label must point to an outer labeled loop", x.Tok)
	return true
}

// feActual are the statements of feStmt that are not ghost code themselves.
var feActual = map[string]bool{"outline": true, "critical": true, "proof": true, "defer": true, "go": true, "share": true}

func (c *feCheck) special(sc *feScope, x *feStmt) bool {
	old := c.ghost
	defer func() { c.ghost = old }()
	c.ghost = c.ghost || !feActual[x.Op]
	op := x.Op
	if op != "ghost" && op != ":|" && feStmts[feStmtKey(x)] != nil {
		op = "" // a lane has taken it over
	}
	switch op {
	case "ghost":
		switch s := x.Body[0].(type) {
		case *ast.BlockStmt, *ast.DeclStmt, *ast.AssignStmt, *ast.IncDecStmt, *ast.IfStmt, *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt,
			*ast.ExprStmt, *ast.LabeledStmt:
			return c.statement(sc, s)
		}
		c.refuse(x.Pos(), "ghost before this statement")
		return false
	case "assert", "refute", "assume", "inhale", "exhale":
		if feWorst(c.expr(sc, x.Args[0], feInt)) != nil {
			return false
		}
		c.assertion(x.Args[0])
		return true
	case "assert by", "assert by contra":
		ok := feWorst(c.expr(sc, x.Args[0], feInt)) == nil
		if ok = c.statement(sc, x.Body[0]) && ok; !ok {
			return false
		}
		if op == "assert by" {
			c.report(x.Pos(), "assert P by { ... } is currently not supported")
			return true
		}
		c.condition(x.Args[0])
		return true
	case ":|":
		id := x.Args[0].(*ast.Ident)
		t := c.typ(sc, x.Args[1])
		c.define(sc, id, &feEntity{kind: "var", typ: t, ghost: true})
		if cond := c.expr(sc, x.Args[2], feInt); feWorst(t, cond) != nil {
			return false
		}
		c.condition(x.Args[2])
		return true
	}
	key := feStmtKey(x)
	f := feStmts[key]
	if f == nil {
		c.refuse(x.Pos(), "%s has no rule", key)
		return false
	}
	if x.Extra != nil { // the handler types the parts itself, as for a form
		c.guarded(x.Pos(), func() *feType { f(c, sc, x); return feNoResult })
		return true
	}
	ok := true
	if s := c.f.specs[x]; s != nil {
		ok = c.specification(sc, s)
	}
	ok = feWorst(c.exprs(sc, x.Args, feInt)...) == nil && ok
	loops := c.loops
	if x.Op == "outline" {
		c.loops = nil
	}
	ok = c.list(sc, x.Body) && ok
	c.loops = loops
	if ok {
		c.guarded(x.Pos(), func() *feType { f(c, sc, x); return feNoResult })
	}
	return ok
}

// condition is a pure Boolean in the place of a proof annotation.
func (c *feCheck) condition(e ast.Expr) {
	if t := c.typeOf(e); !feComparable(t, feBool) {
		c.report(e.Pos(), "%s is not comparable with bool", t)
	}
	if !c.pure(e, true) {
		c.report(e.Pos(), "expected a pure expression without permissions")
	}
}

// ---- purity

// fePureExpr reports whether an expression has no effect and no permission.
func fePureExpr(c *feCheck, _ *feScope, e ast.Expr) bool { return c.pure(e, true) }

// pure is isPure of GhostExprTyping.scala. With strong unset, accessibility
// predicates are allowed.
func (c *feCheck) pure(e ast.Expr, strong bool) bool {
	all := func(es ...ast.Expr) bool {
		for _, x := range es {
			if x != nil && !c.pure(x, strong) {
				return false
			}
		}
		return true
	}
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		return strong == false || c.uses[x] == nil || c.uses[x].kind != "pred"
	case *ast.BasicLit:
		return true
	case *ast.UnaryExpr:
		return x.Op != token.ARROW && all(x.X)
	case *ast.StarExpr:
		return all(x.X)
	case *ast.BinaryExpr:
		return all(x.X, x.Y)
	case *ast.SelectorExpr:
		return c.asType[feUnparen(x.X)] || all(x.X)
	case *ast.IndexExpr:
		return all(x.X, x.Index)
	case *ast.SliceExpr:
		return all(x.X, x.Low, x.High, x.Max)
	case *ast.TypeAssertExpr:
		return all(x.X)
	case *ast.CompositeLit:
		switch feUnder(c.typeOf(x)).Kind { // the elements do not count, as upstream has it
		case "slice", "ghostslice", "gomap":
			return false
		case "pred":
			for _, a := range x.Elts {
				if id, ok := feUnparen(a).(*ast.Ident); !(ok && id.Name == "_") && !all(a) {
					return false
				}
			}
		}
		return true
	case *ast.CallExpr:
		switch feExprStem(x) {
		case "call:len", "call:cap":
			return all(x.Args...)
		case "call:new", "call:make", "call:close":
			return false
		}
		if c.asType[feUnparen(x.Fun)] {
			from, to := feUnder(c.typeOf(x.Args[0])), feUnder(c.typeOf(x.Fun))
			return !(from.Kind == "string" && to.Kind == "slice") && all(x.Args...)
		}
		n := c.callee(x)
		if n == nil {
			if c.predicate(x) != nil || feUnder(c.typeOf(x.Fun)).Kind == "pred" {
				return !strong
			}
			c.refuse(x.Pos(), "whether this call is pure")
			return false
		}
		return n.spec.pure && all(x.Fun) && all(x.Args...)
	case *feForm:
		switch x.Op {
		case "let", "unfolding", "asserting", "old", "before", "type", "writePerm", "noPerm", "none", "lowContext", "implements", "func":
			return true
		case "acc", "--*":
			return !strong
		case "update":
			for _, a := range x.Args[1:] {
				if !c.pure(a, true) {
					return false
				}
			}
			return all(x.Args[0])
		case "match":
			for _, m := range x.Extra.([]feMatchClause) {
				if !all(m.value) {
					return false
				}
			}
			return all(x.Args...)
		case "as":
			c.refuse(x.Pos(), "whether a closure call is pure")
			return false
		}
		return all(x.Args...)
	}
	c.refuse(e.Pos(), "whether this expression is pure")
	return false
}

// predicate is the predicate that a call names, or nil.
func (c *feCheck) predicate(x *ast.CallExpr) *feEntity {
	var n *feEntity
	switch f := feUnparen(x.Fun).(type) {
	case *ast.Ident:
		n = c.uses[f]
	case *ast.SelectorExpr:
		n = c.uses[f.Sel]
	}
	if n != nil && n.kind == "pred" {
		return n
	}
	return nil
}
