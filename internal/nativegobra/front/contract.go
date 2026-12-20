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

func contract(fset *token.FileSet, pkg *types.Package, fn *ast.FuncDecl) (requires, ensures []clause, err error) {
	if fn.Doc != nil {
		for _, c := range fn.Doc.List {
			text, ok := specText(c.Text)
			if !ok {
				continue
			}
			p := fset.PositionFor(c.Pos(), false)
			cmd, arg, found := strings.Cut(strings.Join(strings.Fields(text), " "), " ")
			if !found || (cmd != "requires" && cmd != "ensures") {
				return nil, nil, unsupported(p, "unsupported contract clause %q", text)
			}
			s, err := goContract(arg)
			if err != nil {
				return nil, nil, unsupported(p, "%v", err)
			}
			ex, err := parser.ParseExpr(s)
			if err != nil {
				return nil, nil, unsupported(p, "contract syntax: %v", err)
			}
			info := typeInfo()
			// At the opening brace, parameters and results are in scope but
			// body locals are not. Actual source objects preserve shadowing.
			if err := types.CheckExpr(fset, pkg, fn.Body.Lbrace, ex, info); err != nil {
				return nil, nil, unsupported(p, "contract type: %v", err)
			}
			if s, ok := scalar(info.Types[ex].Type); !ok || s.width != 0 {
				return nil, nil, unsupported(p, "contract clause must be Boolean")
			}
			q := clause{expr: ex, info: info, pos: p}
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
