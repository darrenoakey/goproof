package front

import (
	"go/ast"
	"go/token"
)

// validateRawPure admits only terminating, side-effect-free single-expression
// bodies, not a trusted declaration or a promise about an invoked function.
// These bodies go through the same full checked scalar proof as impure raw
// functions and can never escape an overflow obligation.
func validateRawPure(fset *token.FileSet, file *ast.File, all map[int][]specification) error {
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		off := fset.PositionFor(fn.Pos(), false).Offset
		specs := all[off]
		if len(specs) == 0 || specs[len(specs)-1].kind != "pure" {
			continue
		}
		pos := specs[len(specs)-1].pos
		if fn.Body == nil || fn.Recv != nil {
			return unsupported(pos, "abstract pure functions and pure methods are unsupported")
		}
		if len(fn.Body.List) != 1 || fn.Type.Results == nil {
			return unsupported(pos, "raw pure functions require a single expression return")
		}
		ret, ok := fn.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 1 || !pureRawExpr(ret.Results[0]) {
			return unsupported(pos, "raw pure functions require a single expression return without calls or effects")
		}
		all[off] = specs[:len(specs)-1]
	}
	return nil
}

func pureRawExpr(e ast.Expr) bool {
	valid := true
	ast.Inspect(e, func(n ast.Node) bool {
		if !valid {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			// Only language conversions can pass. A shadowing local or
			// function is additionally rejected by go/types and raw AST rules.
			valid = rawIntegerType(x.Fun) && len(x.Args) == 1 && !x.Ellipsis.IsValid()
		case nil, *ast.Ident, *ast.BasicLit, *ast.UnaryExpr, *ast.ParenExpr, *ast.BinaryExpr:
		default:
			valid = false
		}
		return valid
	})
	return valid
}
