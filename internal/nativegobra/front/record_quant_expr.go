package front

import (
	"go/ast"
	"go/constant"
	"go/token"
)

func lowerRecordQuantExpr(x ast.Expr, env map[string]*Expr, depth int) *Expr {
	if depth > 48 {
		return nil
	}
	lower := func(x ast.Expr) *Expr { return lowerRecordQuantExpr(x, env, depth+1) }
	switch v := ast.Unparen(x).(type) {
	case *ast.Ident:
		switch v.Name {
		case "true":
			return truth(true)
		case "false":
			return truth(false)
		}
		return env[v.Name]
	case *ast.SelectorExpr:
		if base, ok := ast.Unparen(v.X).(*ast.Ident); ok {
			return env[base.Name+"."+v.Sel.Name]
		}
	case *ast.BasicLit:
		if v.Kind == token.INT && rawConstantLiteral(v.Value) {
			if n, ok := constant.Int64Val(constant.MakeFromLiteral(v.Value, token.INT, 0)); ok {
				return &Expr{Op: "const", Width: 64, Signed: true, Bits: uint64(n)}
			}
		}
	case *ast.UnaryExpr:
		a := lower(v.X)
		if a == nil {
			return nil
		}
		if v.Op == token.NOT && a.Width == 0 {
			return boolean("not", a)
		}
		if v.Op == token.SUB && a.Width != 0 {
			return &Expr{Op: "neg", Width: 64, Signed: true, Exact: true, Args: []*Expr{a}}
		}
	case *ast.BinaryExpr:
		a, b := lower(v.X), lower(v.Y)
		if a == nil || b == nil || a.Width != b.Width {
			return nil
		}
		op := binaryOps[v.Op]
		switch v.Op {
		case token.LAND, token.LOR:
			if a.Width == 0 {
				return boolean(op, a, b)
			}
		case token.EQL, token.NEQ:
			return boolean(op, a, b)
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if a.Width != 0 {
				return boolean(op, a, b)
			}
		case token.ADD, token.SUB, token.MUL:
			if a.Width != 0 && (v.Op != token.MUL || a.Op == "const" || b.Op == "const") {
				return &Expr{Op: op, Width: 64, Signed: true, Exact: true, Args: []*Expr{a, b}}
			}
		}
	}
	return nil
}
