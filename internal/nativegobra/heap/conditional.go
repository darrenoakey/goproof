package heap

import (
	"fmt"
	"go/ast"
	"go/parser"
	"strings"
)

// A private marker in the parser AST, never a callable source identifier.
const heapConditional = "__goproof_heap_conditional"

func parseHeapAssertion(text string) (ast.Expr, error) {
	if strings.Contains(text, heapConditional) || strings.Contains(text, "//") || strings.Contains(text, "/*") {
		return nil, fmt.Errorf("unsupported heap assertion token")
	}
	if !strings.Contains(text, "?") {
		return parser.ParseExpr(text)
	}
	for _, c := range text {
		if c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || strings.ContainsRune(" _()+-*/<>!=&|,?:", c) {
			continue
		}
		return nil, fmt.Errorf("unsupported conditional assertion token")
	}
	rewritten, err := rewriteHeapConditional(text, 0)
	if err != nil {
		return nil, err
	}
	return parser.ParseExpr(rewritten)
}

// Conditional expressions associate to the right. First identify a
// top-level pair; recurse into all three arms and parenthesized subterms.
func rewriteHeapConditional(text string, depth int) (string, error) {
	if depth > 24 {
		return "", fmt.Errorf("heap conditional nesting limit")
	}
	paren, nested, question := 0, 0, -1
	for i, ch := range text {
		switch ch {
		case '(':
			paren++
		case ')':
			paren--
			if paren < 0 {
				return "", fmt.Errorf("unbalanced heap assertion")
			}
		case '?':
			if paren == 0 {
				if question < 0 {
					question = i
				} else {
					nested++
				}
			}
		case ':':
			if paren != 0 {
				continue
			}
			if question < 0 {
				return "", fmt.Errorf("unpaired conditional colon")
			}
			if nested != 0 {
				nested--
				continue
			}
			return rewriteHeapArms(text[:question], text[question+1:i], text[i+1:], depth)
		}
	}
	if paren != 0 || question >= 0 {
		return "", fmt.Errorf("incomplete heap conditional")
	}
	return rewriteHeapParens(text, depth)
}

func rewriteHeapArms(cond, then, otherwise string, d int) (string, error) {
	arms := []string{cond, then, otherwise}
	for i, part := range arms {
		if strings.TrimSpace(part) == "" {
			return "", fmt.Errorf("empty heap conditional arm")
		}
		var err error
		arms[i], err = rewriteHeapConditional(part, d+1)
		if err != nil {
			return "", err
		}
	}
	return heapConditional + "(" + strings.Join(arms, ",") + ")", nil
}

func rewriteHeapParens(text string, d int) (string, error) {
	var b strings.Builder
	level, start := 0, 0
	for i, ch := range text {
		switch ch {
		case '(':
			if level == 0 {
				start = i
				b.WriteByte('(')
			}
			level++
		case ')':
			level--
			if level == 0 {
				segment, err := rewriteHeapConditional(text[start+1:i], d+1)
				if err != nil {
					return "", err
				}
				b.WriteString(segment)
				b.WriteByte(')')
			}
		default:
			if level == 0 {
				b.WriteRune(ch)
			}
		}
	}
	return b.String(), nil
}
