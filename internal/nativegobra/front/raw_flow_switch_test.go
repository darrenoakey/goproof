package front

import (
	"go/ast"
	"go/types"
	"strings"
	"testing"
)

// TestSwitchRewritten looks at the statements that a switch becomes: the value is read
// once and a type switch compares types from top to bottom, the default last.
func TestSwitchRewritten(t *testing.T) {
	for _, c := range []struct{ name, body, want string }{
		{"values", "switch n {\n\tcase 1, 2:\n\t\tk = 1\n\tdefault:\n\t\tk = 2\n\t}", "$flow1 := n; if $flow1 == (1) || $flow1 == (2); k = 1; else; k = 2"},
		{"conditions", "switch {\n\tcase n > 1:\n\t\tk = 1\n\t}", "if n > 1; k = 1"},
		{"types", "switch y.(type) {\n\tdefault:\n\t\tk = 1\n\tcase bool, nil:\n\t\tk = 2\n\t}", "$flow1 := y; if typeOf($flow1) == type[bool] || $flow1 == nil; k = 2; else; k = 1"},
		{"a variable", "switch i := y.(type) {\n\tcase int:\n\t\tk = i\n\tcase bool:\n\t\tk = 1\n\t}", "$flow1 := y; if typeOf($flow1) == type[int]; i := $flow1.(int); k = i; else; if typeOf($flow1) == type[bool]; k = 1"},
	} {
		t.Run(c.name, func(t *testing.T) {
			f, err := flowRewritten(t, "func f(n int, y interface{}) {\n\tk := 0\n\t"+c.body+"\n}\n", nil)
			if err != nil {
				t.Fatal(err)
			}
			got := strings.Join(flowSwitchLines(flowBody(f, "f").List[1:]), "; ")
			if got != c.want {
				t.Errorf("got  %s\nwant %s", got, c.want)
			}
			if err := f.everyNodeTyped(); err != nil {
				t.Error(err)
			}
		})
	}
}

// flowSwitchLines is flowLines with else branches and the forms of a type switch.
func flowSwitchLines(list []ast.Stmt) (out []string) {
	for _, st := range list {
		switch x := st.(type) {
		case *ast.BlockStmt:
			out = append(out, flowSwitchLines(x.List)...)
		case *ast.IfStmt:
			out = append(append(out, "if "+flowSwitchText(x.Cond)), flowSwitchLines(x.Body.List)...)
			if x.Else != nil {
				out = append(append(out, "else"), flowSwitchLines([]ast.Stmt{x.Else})...)
			}
		default:
			out = append(out, flowLines([]ast.Stmt{st})...)
		}
	}
	return out
}

func flowSwitchText(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.BinaryExpr:
		return flowSwitchText(x.X) + " " + x.Op.String() + " " + flowSwitchText(x.Y)
	case *feForm:
		switch x.Op {
		case "typeOf":
			return "typeOf(" + types.ExprString(x.Args[0]) + ")"
		case "type":
			return "type[" + types.ExprString(x.Type) + "]"
		}
		return x.Op
	}
	return types.ExprString(e)
}
