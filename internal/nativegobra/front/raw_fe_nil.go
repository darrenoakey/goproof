package front

import (
	"go/ast"
	"go/token"
)

// What a bare nil is the nil of, after nilType in resolution/Enclosing.scala: it
// depends on the parent of the nil. The type of nil itself stays feNil. A nil in a
// place that upstream's list does not have, or for which it finds no type, has no
// entry in c.nils, and the lowering refuses it. Upstream falls back to *bool there.

func feIsNil(c *feCheck, e ast.Expr) (*ast.Ident, bool) {
	id, ok := feUnparen(e).(*ast.Ident)
	return id, ok && id.Name == "nil" && c.uses[id] == nil
}

// nilTypes fills c.nils. It runs before the flow lane's rewriting, which moves
// operands away from their parents.
func (c *feCheck) nilTypes() {
	// give says that e is in a place of type t.
	var give func(e ast.Expr, t *feType)
	give = func(e ast.Expr, t *feType) {
		if e == nil {
			return
		}
		if id, ok := feIsNil(c, e); ok {
			if t = feSingle(t); !feBad(t) && t.Kind != "nil" && t.Kind != "variadic" {
				c.nils[id] = t
			}
			return
		}
		if f, ok := feUnparen(e).(*feForm); ok {
			switch f.Op {
			case "old", "before", "unfolding", "asserting":
				give(f.Args[len(f.Args)-1], t)
			}
		}
	}
	each := func(es []ast.Expr, ts []*feType) {
		if len(es) == len(ts) {
			for i, e := range es {
				give(e, ts[i])
			}
		}
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.ValueSpec:
			if x.Type != nil {
				for _, v := range x.Values {
					give(v, c.typeOf(x.Type))
				}
			}
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN && x.Tok != token.DEFINE || len(x.Lhs) != len(x.Rhs) {
				break
			}
			for i, l := range x.Lhs {
				t := c.typeOf(l)
				if id, ok := feUnparen(l).(*ast.Ident); ok && c.uses[id] != nil {
					t = c.uses[id].typ
				}
				give(x.Rhs[i], t)
			}
		case *ast.SendStmt:
			if t := feUnder(feSingle(c.typeOf(x.Chan))); t != nil && t.Kind == "chan" {
				give(x.Value, t.Elem)
			}
		case *ast.ReturnStmt:
			if fn := c.inside[x]; fn != nil {
				var ts []*feType
				feParams(fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { ts = append(ts, c.typeOf(f.Type)) })
				each(x.Results, ts)
			}
		case *ast.CallExpr:
			if feExprStem(x) != "call" {
				break
			}
			if c.asType[feUnparen(x.Fun)] {
				each(x.Args, []*feType{c.typeOf(x.Fun)})
			} else if t := feUnder(feSingle(c.typeOf(x.Fun))); t != nil && (t.Kind == "func" || t.Kind == "pred") {
				each(x.Args, t.Args)
			}
		case *ast.IndexExpr:
			if t := feUnder(feSingle(c.typeOf(x.X))); t != nil && t.Kind == "gomap" {
				give(x.Index, t.Key)
			}
		case *ast.BinaryExpr:
			if x.Op == token.EQL || x.Op == token.NEQ {
				give(x.X, c.typeOf(x.Y))
				give(x.Y, c.typeOf(x.X))
			}
		case *ast.CompositeLit:
			c.nilElements(x, give)
		case *feForm:
			switch x.Op {
			case "?:": // the type of the whole, not of its place
				for _, branch := range x.Args[1:] {
					if _, ok := feIsNil(c, branch); ok {
						give(branch, c.typeOf(x))
					}
				}
			case "elem", "#":
				if t := feUnder(feSingle(c.typeOf(x.Args[1]))); t != nil && (t.Kind == "seq" || t.Kind == "set" || t.Kind == "mset") {
					give(x.Args[0], t.Elem)
				}
			case "update":
				if t := feUnder(feSingle(c.typeOf(x.Args[0]))); t != nil && t.Kind == "seq" {
					for i := 2; i < len(x.Args); i += 2 {
						give(x.Args[i], t.Elem)
					}
				}
			}
		}
		return true
	})
}

// nilElements is expectedMiscType for the elements of a literal.
func (c *feCheck) nilElements(x *ast.CompositeLit, give func(ast.Expr, *feType)) {
	u := feUnder(feSingle(c.typeOf(x)))
	if u == nil {
		return
	}
	for i, e := range x.Elts {
		kv, keyed := e.(*ast.KeyValueExpr)
		switch u.Kind {
		case "array", "slice", "ghostslice", "gomap":
			if keyed {
				e = kv.Value
			}
			give(e, u.Elem)
		case "struct":
			if keyed {
				if id, ok := kv.Key.(*ast.Ident); ok {
					for _, f := range u.Fields {
						if f.Name == id.Name && !f.Embedded {
							give(kv.Value, f.Type)
						}
					}
				}
			} else if i < len(u.Fields) && !u.Fields[i].Embedded {
				give(e, u.Fields[i].Type)
			}
		}
	}
}

// nilValue is the zero value of the type that a nil belongs to.
func (l feLowered) nilValue(r *jumpRun, id *ast.Ident) any {
	t := l.c.nils[id]
	if t == nil {
		return l.stop(r, id, "a nil in this place", "")
	}
	f := feLowerings.Zero[l.c.kindOf(t)]
	if f == nil {
		return l.stop(r, id, "the nil of type "+t.String(), "")
	}
	return f(r, t)
}

// fits reports whether the value of e can stand for one of type to as it is.
func (l feLowered) fits(e ast.Expr, to *feType) bool {
	if id, ok := feIsNil(l.c, e); ok {
		return feSame(l.c.nils[id], to)
	}
	return feSameForm(l.c.typeOf(e), to)
}
