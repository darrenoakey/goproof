package front

import (
	"go/ast"
	"go/token"
)

// A pure function reads memory and gives nothing away. Gobra runs its backend without
// --respectFunctionPrePermAmounts, so an amount in the requires of such a function asks
// for read access only: a caller needs some permission, whatever amount is written.
// The function itself then may not assume more either. If it did, acc(p) && acc(q)
// would tell it that p and q differ, which a caller with p == q never shows. So every
// amount in these clauses becomes a wildcard, for the function and for its callers.

// readOnlyContracts rewrites the requires clauses of all pure functions.
func (c *feCheck) readOnlyContracts() (err error) {
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || !c.f.specs[fn].pure {
			continue
		}
		clauses := c.f.specs[fn].clauses
		for i, q := range clauses {
			if q.kind == "requires" && err == nil {
				clauses[i].expr, err = c.readOnly(q.expr)
			}
		}
	}
	return err
}

// readOnly is e with a wildcard for each amount. An amount that is not certainly
// positive is refused: with an amount of zero nothing is asked for.
func (c *feCheck) readOnly(e ast.Expr) (ast.Expr, error) {
	if feScalar(c.typeOf(e)) == "bool" {
		return e, nil
	}
	parts := func(es ...*ast.Expr) error {
		for _, p := range es {
			part, err := c.readOnly(*p)
			if err != nil {
				return err
			}
			*p = part
		}
		return nil
	}
	wildcard := func(of ast.Expr) *feForm {
		any := &ast.Ident{NamePos: e.Pos(), Name: "_"}
		out := &feForm{BadExpr: feSpan(e.Pos(), e.End()), Op: "acc", Args: []ast.Expr{of, any}}
		c.types[any], c.within[any] = fePerm, true
		c.types[out], c.within[out] = feAssert, true
		return out
	}
	switch x := feUnparen(e).(type) {
	case *ast.BinaryExpr:
		if x.Op == token.LAND {
			return x, parts(&x.X, &x.Y)
		}
	case *ast.CallExpr:
		if c.predicate(x) != nil {
			return wildcard(x), nil
		}
	case *feForm:
		switch x.Op {
		case "==>":
			return x, parts(&x.Args[1])
		case "?:":
			return x, parts(&x.Args[1], &x.Args[2])
		case "forall":
			return x, parts(&x.Args[0])
		case "acc":
			if len(x.Args) == 1 || c.positive(x.Args[1]) {
				return wildcard(x.Args[0]), nil
			}
			return nil, unsupported(c.f.at(e.Pos()), "an amount that may be zero, in the requires of a pure function")
		}
	}
	return nil, unsupported(c.f.at(e.Pos()), "this assertion in the requires of a pure function")
}

// positive reports whether a permission amount is a constant above zero.
func (c *feCheck) positive(e ast.Expr) bool {
	above := func(e ast.Expr) bool {
		v := c.constInCode(e)
		return v != nil && v.Sign() > 0
	}
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		if x.Name == "_" {
			return true
		}
	case *ast.BinaryExpr:
		return x.Op == token.QUO && above(x.X) && above(x.Y)
	case *feForm:
		return x.Op == "writePerm"
	case *ast.CallExpr:
		return c.asType[feUnparen(x.Fun)] && len(x.Args) == 1 && c.positive(x.Args[0])
	}
	return above(e)
}
