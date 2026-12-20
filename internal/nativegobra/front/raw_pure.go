package front

import (
	"go/ast"
	"go/token"
)

// validateRawPure admits only terminating, side-effect-free single-expression
// bodies, not a trusted declaration or a promise about an invoked function.
// These bodies go through the same full checked scalar proof as impure raw
// functions and can never escape an overflow obligation.
func validateRawPure(fset *token.FileSet, file *ast.File, all map[int][]specification, pure map[int]bool, checked bool) error {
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
		if !checked {
			if !booleanPureSignature(fn) {
				return unsupported(pos, "unchecked raw pure functions require Boolean parameters and result")
			}
		}
		pure[off] = true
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
		case nil, *ast.Ident, *ast.BasicLit, *ast.UnaryExpr, *ast.ParenExpr, *ast.BinaryExpr, *ast.IndexExpr:
		default:
			valid = false
		}
		return valid
	})
	return valid
}

func booleanPureSignature(fn *ast.FuncDecl) bool {
	scalarBool := func(e ast.Expr) bool { id, ok := e.(*ast.Ident); return ok && id.Name == "bool" }
	if fn.Type.Results.NumFields() != 1 || !scalarBool(fn.Type.Results.List[0].Type) {
		return false
	}
	for _, f := range fn.Type.Params.List {
		if !scalarBool(f.Type) || len(f.Names) == 0 {
			return false
		}
	}
	return true
}

// Assertions were replaced by empty statements before Go checking. Make
// their local reads visible to go/types without changing verifier execution;
// the original terms themselves are checked after restoring the AST.
func markRawAssertionReads(fset *token.FileSet, file *ast.File, marks map[*ast.EmptyStmt]specification) (func(), error) {
	type replacement struct {
		block    *ast.BlockStmt
		index    int
		original ast.Stmt
	}
	var saved []replacement
	var failure error
	ast.Inspect(file, func(n ast.Node) bool {
		if failure != nil {
			return false
		}
		b, ok := n.(*ast.BlockStmt)
		if !ok {
			return true
		}
		for i, st := range b.List {
			e, ok := st.(*ast.EmptyStmt)
			if !ok {
				continue
			}
			spec, marked := marks[e]
			if !marked {
				continue
			}
			// Separate annotation keywords and implication from the Go AST
			// before the marker extracts variable names.
			text, err := goContract(spec.arg)
			if err != nil {
				failure = unsupported(fset.PositionFor(st.Pos(), false), "%v", err)
				return false
			}
			spec.arg = text
			replacementStmt, err := opaqueAssertMarker(spec, st.Pos())
			if err != nil {
				failure = err
				return false
			}
			saved = append(saved, replacement{b, i, st})
			b.List[i] = replacementStmt
		}
		return true
	})
	return func() {
		for _, r := range saved {
			r.block.List[r.index] = r.original
		}
	}, failure
}
