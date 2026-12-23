package front

import (
	"go/ast"
	"go/token"
)

// Variables declared with @ are memory (INTEGRATION.md, section 1). The executor's
// variable of that name holds the reference and never the value, so no code may look
// the name up as if it were the value: every place in such memory has the keys mem:name,
// mem:sel or mem:index alone, and what has no handler for them is refused.

// memory is the key of a place in the memory of a shared variable, or "": the variable,
// a field of a struct or an element of an array in it. A pointer or a slice on the way
// leads elsewhere.
func (c *feCheck) memory(e ast.Expr) string {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		if n := c.uses[x]; n != nil && n.variable() && n.shared {
			return "mem:name"
		}
	case *ast.SelectorExpr:
		n, base := c.uses[x.Sel], c.typeOf(x.X)
		if n != nil && n.kind == "field" && c.kindOf(base) == "struct" && !c.throughPointer(base, x.Sel.Name) && c.memory(x.X) != "" {
			return "mem:sel"
		}
	case *ast.IndexExpr:
		if c.kindOf(c.typeOf(x.X)) == "array" && c.memory(x.X) != "" {
			return "mem:index"
		}
	}
	return ""
}

// sharedHere are the names declared with @ that this package still has. c.f.shared may
// be common to several packages, and has names of bodies that were taken away.
func (c *feCheck) sharedHere() (out []*ast.Ident) {
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && c.f.shared[id] {
			out = append(out, id)
		}
		return true
	})
	return out
}

// sharedNames prepares the bodies after the rewriting. A name that was made without its
// entity, but is that of a shared variable, refuses the file. The target of an
// assignment to a shared variable gets parentheses: the executor takes a bare name for
// a variable that a loop writes, and would give it another reference at the loop's head.
func (c *feCheck) sharedNames() (err error) {
	for _, id := range c.sharedHere() {
		if n := c.uses[id]; n == nil || n.kind != "var" {
			return unsupported(c.f.at(id.Pos()), "%s is shared and not a local variable", id.Name)
		}
	}
	target := func(e ast.Expr) ast.Expr {
		if id, ok := e.(*ast.Ident); ok && c.memory(id) != "" {
			return &ast.ParenExpr{Lparen: id.Pos(), X: id, Rparen: id.End()}
		}
		return e
	}
	for fn, locals := range c.locals {
		names := map[string]bool{}
		for _, n := range locals {
			if n.shared {
				names[n.id.Name] = true
			}
		}
		if len(names) == 0 {
			continue
		}
		if fn == nil || fn.Body == nil {
			return unsupported(c.f.at(locals[0].id.Pos()), "a shared variable outside a function body")
		}
		plain := map[*ast.Ident]bool{}
		c.f.feWalk(fn.Body, func(n ast.Node) bool {
			c.plainNames(n, plain)
			switch x := n.(type) {
			case *ast.Ident:
				if names[x.Name] && c.uses[x] == nil && !plain[x] && err == nil {
					err = unsupported(c.f.at(x.Pos()), "a use of the shared variable %s that was not resolved", x.Name)
				}
			case *ast.AssignStmt:
				if x.Tok != token.DEFINE {
					for i, l := range x.Lhs {
						x.Lhs[i] = target(l)
					}
				}
			case *ast.IncDecStmt:
				x.X = target(x.X)
			}
			return err == nil
		})
	}
	return err
}

// sharedStatement runs the declaration of a shared variable. It refuses what would put
// a value under the name of one: a declaration of several, and the result of a call or
// an allocation, which the flow lane has to give to a new name first.
func (l feLowered) sharedStatement(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) (own bool) {
	c := l.c
	var names []*ast.Ident
	var values []ast.Expr
	declares := false
	switch x := st.(type) {
	case *ast.AssignStmt:
		for _, e := range x.Lhs {
			if id, ok := feUnparen(e).(*ast.Ident); ok {
				names = append(names, id)
			}
		}
		values, declares = x.Rhs, x.Tok == token.DEFINE
	case *ast.DeclStmt:
		if d, ok := x.Decl.(*ast.GenDecl); ok {
			for _, sp := range d.Specs {
				if v, ok := sp.(*ast.ValueSpec); ok {
					names, values = append(names, v.Names...), append(values, v.Values...)
				}
			}
		}
		declares = true
	}
	shared := false
	for _, id := range names {
		shared = shared || c.memory(id) != ""
	}
	if !shared {
		return false
	}
	stop := func(what string) bool {
		r.stop(r.fail(st.Pos(), "%s", what))
		return true
	}
	if len(names) != 1 || len(values) > 1 {
		return stop("several variables, one of them shared")
	}
	id, n := names[0], c.uses[names[0]]
	var value ast.Expr
	if len(values) == 1 {
		value = values[0]
		_, makes := feFind(feLowerings.Makes, l.keys(feUnparen(value)))
		if _, f, _ := l.called(value); makes || f != nil && !f.spec.pure {
			return stop("a call or an allocation as the value of a shared variable")
		}
	}
	switch {
	case !declares:
		return false // assign:mem:name
	case n.id != id || id.Name == "_":
		return stop("this declaration of a shared variable")
	case feLowerings.Declares == nil:
		return stop("a shared variable has no meaning in the shared executor")
	case feBad(n.typ) || value != nil && !l.fits(value, n.typ):
		return stop("a value of another form than the shared variable")
	}
	r.site = "assignment_error"
	v, s := feLowerings.Declares(r, id, n.typ, value, s)
	if r.err != nil {
		return true
	}
	if s, ok := r.set(s, id.Name, v, id.Pos()); ok {
		next(s)
	}
	return true
}
