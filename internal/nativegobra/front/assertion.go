package front

import (
	"bytes"
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"sort"
)

// Attach supported comment statements after Go has established lexical scopes.
// Each gets a synthetic statement at the exact position so branch lowering
// visits it in source order with the same variable state as real statements.
func attachAssertions(fset *token.FileSet, pkg *types.Package, file *ast.File, src []byte) (map[*ast.EmptyStmt]clause, error) {
	asserts := make(map[*ast.EmptyStmt]clause)
	blocks := make(map[*ast.BlockStmt][]ast.Stmt)
	for _, group := range file.Comments {
		for _, c := range group.List {
			text, ok := specText(c.Text)
			if !ok {
				continue
			}
			cmd, arg := splitClause(text)
			if cmd != "assert" {
				continue
			}
			p := fset.PositionFor(c.Pos(), false)
			if arg == "" {
				return nil, unsupported(p, "assertion requires a Boolean expression")
			}
			start := bytes.LastIndexByte(src[:p.Offset], '\n') + 1
			if len(bytes.Trim(src[start:p.Offset], " \t\r")) != 0 {
				return nil, unsupported(p, "assertion must be on a standalone line")
			}
			i := sort.Search(len(file.Decls), func(i int) bool { return file.Decls[i].End() > c.Pos() })
			var block *ast.BlockStmt
			if i < len(file.Decls) {
				if fn, ok := file.Decls[i].(*ast.FuncDecl); ok {
					block = assertionBlock(fn.Body, c.Pos())
				}
			}
			if block == nil {
				return nil, unsupported(p, "assertion is not between statements in a supported function block")
			}
			q, err := parseClause(fset, pkg, c.Pos(), p, arg, nil)
			if err != nil {
				return nil, err
			}
			stmt := &ast.EmptyStmt{Semicolon: c.Pos(), Implicit: true}
			asserts[stmt] = q
			blocks[block] = append(blocks[block], stmt)
		}
	}
	for block, stmts := range blocks {
		block.List = append(block.List, stmts...)
		slices.SortFunc(block.List, func(a, b ast.Stmt) int { return cmp.Compare(a.Pos(), b.Pos()) })
	}
	return asserts, nil
}

// Find a statement-list gap; a comment embedded in a condition or multiline
// expression cannot stand for an assertion. Only the already supported block,
// if and for shapes can contain nested assertions.
func assertionBlock(block *ast.BlockStmt, pos token.Pos) *ast.BlockStmt {
	if block == nil || pos <= block.Lbrace || pos >= block.Rbrace {
		return nil
	}
	i := sort.Search(len(block.List), func(i int) bool { return block.List[i].End() > pos })
	if i == len(block.List) || pos < block.List[i].Pos() {
		return block
	}
	return nestedAssertionBlock(block.List[i], pos)
}

func nestedAssertionBlock(stmt ast.Stmt, pos token.Pos) *ast.BlockStmt {
	switch x := stmt.(type) {
	case *ast.BlockStmt:
		return assertionBlock(x, pos)
	case *ast.IfStmt:
		if b := assertionBlock(x.Body, pos); b != nil {
			return b
		}
		return nestedAssertionBlock(x.Else, pos)
	case *ast.ForStmt:
		return assertionBlock(x.Body, pos)
	}
	return nil
}
