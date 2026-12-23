package front

import (
	"go/ast"
	"go/token"
)

// flowShared is the tree of the shared parser, after it was checked and its
// locals have names of their own.
type flowShared struct{ c *feCheck }

// flowSharedFunctions gives every function of a checked file the body that the
// executor runs. It must run after uniqueLocals, once, and before any function is
// lowered. The declarations stay the same nodes: whether a call is part of a cycle,
// and so whether its measure has to decrease, is decided by comparing them.
func flowSharedFunctions(c *feCheck) error {
	bodies := map[*ast.FuncDecl]*ast.BlockStmt{}
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Body == nil || c.f.specs[fn] != nil && c.f.specs[fn].pure {
			continue // the body of a pure function is one expression
		}
		var results []string
		feParams(fn.Type.Results, func(_ *ast.Field, id *ast.Ident) {
			results = append(results, feFieldName(id, "result", len(results)))
		})
		body, refused := flowRewrite(flowShared{c}, fn.Body, results)
		if refused != nil {
			return unsupported(c.f.at(refused.at), "%s", refused.what)
		}
		bodies[fn] = body
	}
	for fn, body := range bodies {
		fn.Body = body
	}
	return nil
}

func (t flowShared) walk(n ast.Node, visit func(ast.Node) bool) bool {
	return t.c.f.feWalk(n, visit) == nil
}

func (t flowShared) call(x *ast.CallExpr) (results int, runs, known bool) {
	if feExprStem(x) != "call" || t.c.asType[feUnparen(x.Fun)] || t.c.predicate(x) != nil {
		return 0, false, true
	}
	n := t.c.callee(x)
	if n == nil || n.spec == nil || n.fn == nil {
		return 0, false, false // a closure, or not resolved
	}
	if n.ofInterface() && feLowerings.Through == nil {
		return 0, false, false // no lane says what such a call relies on
	}
	if n.spec.pure {
		return 1, false, true
	}
	feParams(n.fn.Type.Results, func(*ast.Field, *ast.Ident) { results++ })
	return results, true, true
}

// makes follows Desugar.scala: each of these writes a statement that allocates. An
// address of anything but a literal, such as &x, makes nothing, although it has the
// same lowering key. Other lanes add to this with feLowering.Makes.
func (t flowShared) makes(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return false // what is in it is asked for itself
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			_, literal := feUnparen(x.X).(*ast.CompositeLit)
			return literal
		}
	case *ast.CallExpr:
		switch feExprStem(x) {
		case "call:new", "call:make":
			return true
		}
	case *ast.CompositeLit:
		switch u := feUnder(t.c.typeOf(x)); {
		case feBad(u):
			return false
		case u.Kind == "slice" || u.Kind == "ghostslice" || u.Kind == "gomap":
			return true
		}
	}
	if t.c.asType[feUnparen(e)] || feBad(t.c.typeOf(e)) {
		return false
	}
	_, ok := feFind(feLowerings.Makes, feLowered{c: t.c}.keys(e))
	return ok
}

func (t flowShared) fields(x *ast.CompositeLit) (names []string, named bool) {
	u := feUnder(t.c.typeOf(x))
	if feBad(u) || u.Kind != "struct" {
		// Of an ADT the order is not known here: literal refuses if it matters.
		return nil, !feBad(u) && u.Kind == "adt"
	}
	for _, f := range u.Fields {
		names = append(names, f.Name)
	}
	return names, true
}

// holds leaves plain variables to feLowered.convertStatement, which converts a value or
// stops. Assignments to memory do not look at the form of the value.
func (t flowShared) holds(to, from ast.Expr) bool {
	typ := t.c.typeOf(to)
	if id, ok := feUnparen(to).(*ast.Ident); ok {
		if !t.inMemory(id) {
			return true
		}
		typ = t.c.variableType(id)
	}
	return feSameForm(t.c.typeOf(from), typ)
}

// valueAndOK goes by the form alone. If no lane has it in feLowering.Several, the
// executor refuses the statement.
func (t flowShared) valueAndOK(e ast.Expr) bool {
	form := false
	switch x := e.(type) {
	case *ast.IndexExpr:
		u := feUnder(t.c.typeOf(x.X))
		form = !feBad(u) && (u.Kind == "gomap" || u.Kind == "dict")
	case *ast.UnaryExpr:
		form = x.Op == token.ARROW
	case *ast.TypeAssertExpr:
		form = x.Type != nil
	}
	return form && len(feMulti(t.c.typeOf(e))) == 2
}

func (t flowShared) inMemory(id *ast.Ident) bool { return t.c.memory(id) != "" }

func (t flowShared) declares(id *ast.Ident) bool {
	n := t.c.uses[id]
	return n != nil && n.id == id
}

func (t flowShared) stays(ast.Stmt) bool { return false }
func (t flowShared) prefix() string      { return "$flow" }

func (t flowShared) same(new, old ast.Node) {
	c := t.c
	if s := c.f.specs[old]; s != nil {
		c.f.specs[new] = s
	}
	if c.f.ghost[old] {
		c.f.ghost[new] = true
	}
	if c.within[old] {
		c.within[new] = true
	}
	if m, ok := c.meaning[old]; ok {
		c.meaning[new] = m
	}
	switch o := old.(type) {
	case *ast.ReturnStmt:
		if n, ok := new.(*ast.ReturnStmt); ok {
			c.inside[n] = c.inside[o]
		}
	case ast.Expr:
		n, ok := new.(ast.Expr)
		if !ok {
			return
		}
		if typ, had := c.types[feUnparen(o)]; had {
			c.types[feUnparen(n)] = typ
		}
		if want, had := c.want[feUnparen(o)]; had {
			c.want[feUnparen(n)] = want
		}
	}
}

// typed gives new the type of the value of like. That is the type its place asks for
// if like is an integer where, for example, a permission is wanted: feLowered.value
// goes by the same rule.
func (t flowShared) typed(new, like ast.Expr) {
	typ, want := t.c.typeOf(like), t.c.context(like)
	if feScalar(typ) == "int" && !feBad(want) && feScalar(want) != "int" {
		typ = want
	}
	t.c.types[feUnparen(new)] = typ
}

func (t flowShared) condition(new ast.Expr) { t.c.types[feUnparen(new)] = feBool }

func (t flowShared) result(name *ast.Ident, of ast.Expr, i int) {
	typ := t.c.typeOf(of)
	if several := feMulti(typ); several != nil {
		typ = feUnknown
		if i < len(several) {
			typ = several[i]
		}
	}
	t.c.types[name] = typ
}

// targets is what the lowering of calls looks for.
func (t flowShared) targets(x *ast.CallExpr, names []*ast.Ident) {
	t.c.record(x, feTargets(names))
}
