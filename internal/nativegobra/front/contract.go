package front

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
)

func specText(text string) (string, bool) {
	if !strings.HasPrefix(text, "//") {
		return "", false
	}
	text = strings.TrimSpace(text[2:])
	if !strings.HasPrefix(text, "@") {
		return "", false
	}
	return strings.TrimSpace(text[1:]), true
}

type clause struct {
	expr ast.Expr
	info *types.Info
	pos  token.Position
}

func splitClause(text string) (string, string) {
	cmd, arg, _ := strings.Cut(strings.Join(strings.Fields(text), " "), " ")
	return cmd, arg
}

func contract(fset *token.FileSet, pkg *types.Package, fn *ast.FuncDecl, params *types.Tuple) (requires, ensures []clause, err error) {
	if fn.Doc != nil {
		for _, c := range fn.Doc.List {
			text, ok := specText(c.Text)
			if !ok {
				continue
			}
			p := fset.PositionFor(c.Pos(), false)
			cmd, arg := splitClause(text)
			if arg == "" || (cmd != "requires" && cmd != "ensures") {
				return nil, nil, unsupported(p, "unsupported contract clause %q", text)
			}
			var oldParams *types.Tuple
			if cmd == "ensures" {
				oldParams = params
			}
			// At the opening brace, parameters and results are in scope but
			// body locals are not. Actual source objects preserve shadowing.
			q, err := parseClause(fset, pkg, fn.Body.Lbrace, p, arg, oldParams)
			if err != nil {
				return nil, nil, err
			}
			if cmd == "requires" {
				requires = append(requires, q)
			} else {
				ensures = append(ensures, q)
			}
		}
	}
	if len(ensures) == 0 {
		return nil, nil, unsupported(fset.PositionFor(fn.Pos(), false), "function %s lacks a postcondition", fn.Name.Name)
	}
	return requires, ensures, nil
}

func parseClause(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple) (clause, error) {
	s, err := goContract(arg)
	if err != nil {
		return clause{}, unsupported(p, "%v", err)
	}
	ex, err := parser.ParseExpr(s)
	if err != nil {
		return clause{}, unsupported(p, "specification syntax: %v", err)
	}
	var oldRefs []*ast.Ident
	ex, err = desugarOld(ex, oldParams != nil, &oldRefs)
	if err != nil {
		return clause{}, unsupported(p, "%v", err)
	}
	info := typeInfo()
	if err := types.CheckExpr(fset, pkg, scope, ex, info); err != nil {
		return clause{}, unsupported(p, "specification type: %v", err)
	}
	for _, id := range oldRefs {
		found := false
		for i := 0; i < oldParams.Len(); i++ {
			if info.Uses[id] == oldParams.At(i) {
				found = true
				break
			}
		}
		if !found {
			return clause{}, unsupported(p, "old operand %q is not an input parameter", id.Name)
		}
	}
	if s, ok := scalar(info.Types[ex].Type); !ok || s.width != 0 {
		return clause{}, unsupported(p, "specification clause must be Boolean")
	}
	return clause{expr: ex, info: info, pos: p}, nil
}

// Pinned Gobra substitutes original input values for scalar parameters in the
// function contract (Desugar.functionMemberOrLitD, specCtx). For such a name
// old(x) is exactly x: there are no heap reads. Rewrite just that form before
// Go type-checking, then verify each operand by its resolved object identity.
func desugarOld(e ast.Expr, allowed bool, refs *[]*ast.Ident) (ast.Expr, error) {
	var children []*ast.Expr
	switch x := e.(type) {
	case *ast.CallExpr:
		if id, ok := x.Fun.(*ast.Ident); ok && id.Name == "old" {
			if !allowed {
				return nil, fmt.Errorf("old is only supported in postconditions")
			}
			if len(x.Args) != 1 || x.Ellipsis.IsValid() {
				return nil, fmt.Errorf("expected old(inputParameter)")
			}
			operand, ok := ast.Unparen(x.Args[0]).(*ast.Ident)
			if !ok {
				return nil, fmt.Errorf("old operand must be a scalar input parameter")
			}
			*refs = append(*refs, operand)
			return &ast.ParenExpr{Lparen: x.Lparen, X: x.Args[0], Rparen: x.Rparen}, nil
		}
		children = append(children, &x.Fun)
		for i := range x.Args {
			children = append(children, &x.Args[i])
		}
	case *ast.ParenExpr:
		children = append(children, &x.X)
	case *ast.UnaryExpr:
		children = append(children, &x.X)
	case *ast.BinaryExpr:
		children = append(children, &x.X, &x.Y)
	}
	for _, child := range children {
		changed, err := desugarOld(*child, allowed, refs)
		if err != nil {
			return nil, err
		}
		*child = changed
	}
	return e, nil
}

// Gobra implication binds below || and associates to the right. Rewrite it
// as short-circuit Boolean operators; parentheses enforce the same grouping.
// The supported contract characters are intentionally limited, so comments,
// indexing, quantifiers and strings cannot alter the rewrite or be ignored.
func goContract(s string) (string, error) {
	if len(s) > 4096 {
		return "", fmt.Errorf("contract clause exceeds size limit")
	}
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') ||
			(r >= '0' && r <= '9') || strings.ContainsRune(" _().+-*!<>=&|", r) {
			continue
		}
		return "", fmt.Errorf("unsupported contract character %q", r)
	}
	return rewriteImplication(s)
}

func rewriteImplication(s string) (string, error) {
	var out strings.Builder
	depth, start := 0, 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			if depth == 0 {
				start = i
			}
			depth++
		case ')':
			depth--
			if depth < 0 {
				return "", fmt.Errorf("unbalanced contract parentheses")
			}
			if depth == 0 {
				arg, err := rewriteImplication(s[start+1 : i])
				if err != nil {
					return "", err
				}
				out.WriteByte('(')
				out.WriteString(arg)
				out.WriteByte(')')
			}
		default:
			if depth == 0 {
				if strings.HasPrefix(s[i:], "==>") {
					right, err := rewriteImplication(s[i+3:])
					if err != nil {
						return "", err
					}
					return "(!(" + out.String() + ") || (" + right + "))", nil
				}
				out.WriteByte(s[i])
			}
		}
	}
	if depth != 0 {
		return "", fmt.Errorf("unbalanced contract parentheses")
	}
	return out.String(), nil
}
