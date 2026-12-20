package front

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// widenRawIntegerGuard bridges the Gobra rule that such integer operands
// compare as mathematical integers. Go's checker coerces the literal to the
// machine type and rejects e.g. x:int8 <= 250. For ordinary typed scalar names
// and literals only, insert a provably value-preserving wider conversion. Do
// not fix unrelated type errors, widen executable Go, or alter dynamic terms.
func widenRawIntegerGuard(fset *token.FileSet, pkg *types.Package, scope token.Pos, e ast.Expr) bool {
	lex := pkg.Scope().Innermost(scope)
	if lex == nil {
		return false
	}
	changed := false
	ast.Inspect(e, func(node ast.Node) bool {
		b, ok := node.(*ast.BinaryExpr)
		if !ok {
			return true
		}
		switch b.Op {
		case token.LSS, token.LEQ, token.EQL, token.NEQ, token.GEQ, token.GTR:
		default:
			return true
		}
		_, ident := ast.Unparen(b.X).(*ast.Ident)
		name, literal := &b.X, b.Y
		if !ident {
			name, literal = &b.Y, b.X
		}
		id, ok := ast.Unparen(*name).(*ast.Ident)
		if !ok || !integerLiteral(literal) {
			return true
		}
		_, found := lex.LookupParent(id.Name, scope)
		v, ok := found.(*types.Var)
		if !ok {
			return true
		}
		typ, ok := v.Type().(*types.Basic)
		if !ok || typ.Kind() == types.Int || typ.Kind() == types.Uint {
			return true // no implicit assumptions about the target int width
		}
		s, ok := scalar(typ)
		if !ok || s.width == 0 || s.width >= 64 {
			return true
		}
		info := typeInfo()
		if types.CheckExpr(fset, pkg, scope, literal, info) != nil || info.Types[literal].Value == nil {
			return true
		}
		c := info.Types[literal].Value
		if c.Kind() != constant.Int {
			return true
		}
		if _, err := lowerConst(s, c); err == nil {
			return true // leave originally valid expressions alone
		}
		wide := "uint64"
		if s.signed {
			wide = "int64"
		}
		_, builtin := lex.LookupParent(wide, scope)
		if builtin != types.Universe.Lookup(wide) {
			return true
		}
		if _, err := lowerConst(shape{width: 64, signed: s.signed}, c); err != nil {
			return true
		}
		*name = &ast.CallExpr{Fun: ast.NewIdent(wide), Args: []ast.Expr{*name}}
		changed = true
		return true
	})
	return changed
}

func integerLiteral(e ast.Expr) bool {
	switch n := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		return n.Kind == token.INT
	case *ast.UnaryExpr:
		lit, ok := ast.Unparen(n.X).(*ast.BasicLit)
		return ok && lit.Kind == token.INT && (n.Op == token.ADD || n.Op == token.SUB)
	}
	return false
}
