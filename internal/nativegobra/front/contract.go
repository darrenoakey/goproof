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

type specification struct {
	kind, arg string
	pos       token.Position
}

func contract(fset *token.FileSet, pkg *types.Package, fn *ast.FuncDecl, params *types.Tuple, raw *rawFunctionSpec) (requires, ensures []clause, err error) {
	var specs []specification
	if raw != nil {
		specs = raw.clauses
	} else if fn.Doc != nil {
		for _, c := range fn.Doc.List {
			if text, ok := specText(c.Text); ok {
				cmd, arg := splitClause(text)
				specs = append(specs, specification{cmd, arg, fset.PositionFor(c.Pos(), false)})
			}
		}
	}
	for _, spec := range specs {
		if spec.arg == "" || (spec.kind != "requires" && spec.kind != "ensures") {
			return nil, nil, unsupported(spec.pos, "unsupported contract clause %q", spec.kind+" "+spec.arg)
		}
		var oldParams *types.Tuple
		if spec.kind == "ensures" {
			oldParams = params
		}
		// The opening brace has the parameters and results in scope, but no
		// body locals. Actual source objects preserve shadowing.
		q, err := parseClauseWith(fset, pkg, fn.Body.Lbrace, spec.pos, spec.arg, oldParams, raw != nil && !raw.checkedInteger && !raw.mathematical, raw != nil && raw.checkedInteger && spec.kind == "requires")
		if err != nil {
			return nil, nil, err
		}
		if spec.kind == "requires" {
			requires = append(requires, q)
		} else {
			ensures = append(ensures, q)
		}
	}
	if raw == nil && len(ensures) == 0 {
		return nil, nil, unsupported(fset.PositionFor(fn.Pos(), false), "function %s lacks a postcondition", fn.Name.Name)
	}
	return requires, ensures, nil
}

func parseClause(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple) (clause, error) {
	return parseClauseMode(fset, pkg, scope, p, arg, oldParams, false)
}

func parseClauseMode(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple, booleanOnly bool) (clause, error) {
	return parseClauseWith(fset, pkg, scope, p, arg, oldParams, booleanOnly, false)
}

func parseClauseWith(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple, booleanOnly, widenRawGuard bool) (clause, error) {
	q, err := parseTermWith(fset, pkg, scope, p, arg, oldParams, booleanOnly, widenRawGuard)
	if err != nil {
		return clause{}, err
	}
	if s, ok := scalar(q.info.Types[q.expr].Type); !ok || s.width != 0 {
		return clause{}, unsupported(p, "specification clause must be Boolean")
	}
	return q, nil
}

// parseTerm type-checks a scalar specification expression at scope.
func parseTerm(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple, booleanOnly bool) (clause, error) {
	return parseTermWith(fset, pkg, scope, p, arg, oldParams, booleanOnly, false)
}

func parseTermWith(fset *token.FileSet, pkg *types.Package, scope token.Pos, p token.Position, arg string, oldParams *types.Tuple, booleanOnly, widenRawGuard bool) (clause, error) {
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
	if booleanOnly {
		var call ast.Node
		ast.Inspect(ex, func(n ast.Node) bool {
			if _, ok := n.(*ast.CallExpr); ok {
				call = n
			}
			return call == nil
		})
		if call != nil {
			return clause{}, unsupported(p, "calls and conversions in a raw Boolean specification are unsupported")
		}
	}
	info := typeInfo()
	if err := types.CheckExpr(fset, pkg, scope, ex, info); err != nil {
		if !widenRawGuard || !widenRawIntegerGuard(fset, pkg, scope, ex) {
			return clause{}, unsupported(p, "specification type: %v", err)
		}
		info = typeInfo()
		if err := types.CheckExpr(fset, pkg, scope, ex, info); err != nil {
			return clause{}, unsupported(p, "specification type: %v", err)
		}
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
	if _, ok := scalar(info.Types[ex].Type); !ok {
		return clause{}, unsupported(p, "specification expression must be scalar")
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
			(r >= '0' && r <= '9') || strings.ContainsRune(" _().+-*/%!<>=&|^", r) {
			continue
		}
		return "", fmt.Errorf("unsupported contract character %q", r)
	}
	if strings.Contains(s, "//") || strings.Contains(s, "/*") {
		return "", fmt.Errorf("comments inside a contract clause are unsupported")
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
