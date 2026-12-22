package front

import (
	"cmp"
	"go/ast"
	"go/token"
	"math/big"
	"slices"
)

// Go and Gobra reject a constant expression that does not fit the type of its
// place. The jump and package lanes calculate with unbounded numbers and do not
// know the place, so they refuse a file in which any constant that is written or
// calculated is outside int. That also refuses some legal files, such as one with a
// large constant without a type; nothing is claimed about those.

// constantRange is the value of e if it is an integer constant, and nil otherwise.
// It calls outside for every constant in e that is not in the range of int. named
// is the value of a constant by its name, or nil.
func constantRange(e ast.Expr, named func(ast.Expr) *big.Int, outside func(token.Pos)) *big.Int {
	v := func() *big.Int {
		switch x := e.(type) {
		case *ast.ParenExpr:
			return constantRange(x.X, named, outside)
		case *ast.BasicLit:
			if x.Kind == token.INT {
				if n, ok := new(big.Int).SetString(x.Value, 0); ok {
					return n
				}
			}
		case *ast.Ident, *ast.SelectorExpr:
			return named(x)
		case *ast.UnaryExpr:
			n := constantRange(x.X, named, outside)
			switch {
			case n == nil:
			case x.Op == token.SUB:
				return new(big.Int).Neg(n)
			case x.Op == token.ADD:
				return n
			}
		case *ast.BinaryExpr:
			a, b := constantRange(x.X, named, outside), constantRange(x.Y, named, outside)
			if a == nil || b == nil {
				return nil
			}
			switch {
			case x.Op == token.ADD:
				return new(big.Int).Add(a, b)
			case x.Op == token.SUB:
				return new(big.Int).Sub(a, b)
			case x.Op == token.MUL:
				return new(big.Int).Mul(a, b)
			case x.Op == token.QUO && b.Sign() != 0:
				return new(big.Int).Quo(a, b)
			case x.Op == token.REM && b.Sign() != 0:
				return new(big.Int).Rem(a, b)
			}
		case *ast.CallExpr:
			for _, a := range x.Args {
				constantRange(a, named, outside)
			}
		}
		return nil
	}()
	if v != nil && !v.IsInt64() {
		outside(e.Pos())
	}
	return v
}

// inRange refuses a file with a constant outside int, in its code, if that is
// given, or in a clause.
func (l *jumpLane) inRange(code *ast.File, named func(ast.Expr) *big.Int) error {
	var err error
	if code != nil {
		ast.Inspect(code, func(n ast.Node) bool {
			e, ok := n.(ast.Expr)
			if !ok || err != nil {
				return err == nil
			}
			constantRange(e, named, func(p token.Pos) { err = l.fail(p, "a constant outside the range of int") })
			return true
		})
	}
	var clauses []jumpClause
	for _, q := range l.asserts {
		clauses = append(clauses, q)
	}
	for _, by := range []map[int][]jumpClause{l.loops, l.specs} {
		for _, qs := range by {
			clauses = append(clauses, qs...)
		}
	}
	slices.SortFunc(clauses, func(a, b jumpClause) int { return cmp.Compare(a.pos.Offset, b.pos.Offset) })
	for _, q := range clauses {
		for _, e := range q.parts {
			ast.Inspect(e, func(n ast.Node) bool {
				if e, ok := n.(ast.Expr); ok && err == nil {
					constantRange(e, named, func(token.Pos) { err = unsupported(q.pos, "a constant outside the range of int") })
				}
				return err == nil
			})
		}
	}
	return err
}

// constantNamed is the integer constant that e names in f, or nil. A local that
// hides a constant is taken for it, which can only refuse more.
func (f *pkgFile) constantNamed(home *pkgPackage, e ast.Expr) *big.Int {
	from := func(p *pkgPackage, name string) *big.Int {
		if p == nil {
			return nil
		}
		if k := p.consts[name]; k != nil {
			return k.num
		}
		return nil
	}
	switch x := e.(type) {
	case *ast.Ident:
		if n := from(home, x.Name); n != nil {
			return n
		}
		for _, imp := range f.dots {
			if n := from(imp.pkg, x.Name); n != nil {
				return n
			}
		}
	case *ast.SelectorExpr:
		if id, ok := x.X.(*ast.Ident); ok {
			for _, imp := range f.named[id.Name] {
				if n := from(imp.pkg, x.Sel.Name); n != nil {
					return n
				}
			}
		}
	}
	return nil
}
