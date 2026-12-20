package front

import (
	"go/ast"
	"go/token"
)

// Gobra v26.09 resolves a short-declaration name in the current scope:
// an existing local is an assignment and a name in a parent scope shadows.
// Its StmtTyping.PShortVarDecl does not require a new identifier. Apply that
// rule only to single-name raw heap declarations, before ordinary Go type
// validation of the resulting executable AST. Do not change the source text,
// suppress compiler diagnostics, or normalize multi-name declarations.
func lowerRawHeapShortLocals(fset *token.FileSet, block *ast.BlockStmt) error {
	return rawHeapBlockScope(fset, block, 0)
}

func rawHeapBlockScope(fset *token.FileSet, block *ast.BlockStmt, depth int) error {
	if depth > 8 {
		return unsupported(fset.PositionFor(block.Pos(), false), "raw heap scope depth exceeded")
	}
	locals := make(map[string]bool)
	for _, stmt := range block.List {
		switch x := stmt.(type) {
		case *ast.AssignStmt:
			if x.Tok != token.DEFINE {
				continue
			}
			pos := fset.PositionFor(x.TokPos, false)
			if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
				return unsupported(pos, "raw heap short declarations require one local and one initializer")
			}
			name, ok := x.Lhs[0].(*ast.Ident)
			if !ok || name.Name == "_" || !gobraIdentifier(name.Name) || gobraScalarType(name.Name, true) || name.Name == "true" || name.Name == "false" {
				return unsupported(pos, "raw heap short declaration requires a nonreserved scalar name")
			}
			if locals[name.Name] {
				x.Tok = token.ASSIGN
			} else {
				locals[name.Name] = true
			}
		case *ast.BlockStmt:
			if err := rawHeapBlockScope(fset, x, depth+1); err != nil {
				return err
			}
		case *ast.IfStmt:
			if x.Init != nil {
				return unsupported(fset.PositionFor(x.Init.Pos(), false), "raw heap if initializers are unsupported")
			}
			if err := rawHeapBlockScope(fset, x.Body, depth+1); err != nil {
				return err
			}
			if other, ok := x.Else.(*ast.BlockStmt); ok {
				if err := rawHeapBlockScope(fset, other, depth+1); err != nil {
					return err
				}
			}
		}
	}
	return nil
}
