package front

import (
	"fmt"
	"go/ast"
)

// flowShared is the tree of the shared parser, after it was checked and its
// locals have names of their own.
type flowShared struct{ c *feCheck }

// flowSharedFunction is fn with the body that the executor runs. It must run
// after uniqueLocals and before the clauses of fn are filed.
func flowSharedFunction(c *feCheck, fn *ast.FuncDecl) (*ast.FuncDecl, error) {
	var results []string
	feParams(fn.Type.Results, func(_ *ast.Field, id *ast.Ident) {
		name := fmt.Sprintf("$result%d", len(results))
		if id != nil && id.Name != "_" {
			name = id.Name
		}
		results = append(results, name)
	})
	body, refused := flowRewrite(flowShared{c}, fn.Body, results)
	if refused != nil {
		return nil, unsupported(c.f.at(refused.at), "%s", refused.what)
	}
	out := *fn
	out.Body = body
	flowShared{c}.same(&out, fn)
	return &out, nil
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
		return 0, false, false // a closure, a member of an interface, or not resolved
	}
	if n.spec.pure {
		return 1, false, true
	}
	feParams(n.fn.Type.Results, func(*ast.Field, *ast.Ident) { results++ })
	return results, true, true
}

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
	case *ast.RangeStmt:
		if n, ok := new.(*ast.RangeStmt); ok && c.f.with[o] != nil {
			c.f.with[n] = c.f.with[o]
		}
	case ast.Expr:
		if n, ok := new.(ast.Expr); ok {
			t.typed(n, o)
		}
	}
}

func (t flowShared) typed(new, like ast.Expr) { t.c.types[feUnparen(new)] = t.c.typeOf(like) }
func (t flowShared) condition(new ast.Expr)   { t.c.types[feUnparen(new)] = feBool }

func (t flowShared) result(name *ast.Ident, of *ast.CallExpr, i int) {
	typ := t.c.typeOf(of)
	if several := feMulti(typ); several != nil {
		typ = feUnknown
		if i < len(several) {
			typ = several[i]
		}
	}
	t.c.types[name] = typ
}

// targets is recorded as the meaning of the call: the names that hold its results.
func (t flowShared) targets(x *ast.CallExpr, names []*ast.Ident) {
	t.c.record(x, flowTargets(names))
}

// flowTargets are the variables that a call in a statement assigns to.
type flowTargets []*ast.Ident
