package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"testing"
)

// These tests look at what the rewriting makes of a checked file. They need no lane
// that lowers maps or interfaces.

// flowRewritten checks a file and rewrites its functions, as feCheck.prepare does.
// change, if any, runs between the two.
func flowRewritten(t *testing.T, src string, change func(c *feCheck)) (*feCheck, error) {
	t.Helper()
	c, err := checkOnly("s.gobra", []byte("package s\n\n"+src))
	if err != nil {
		t.Fatalf("the file was refused: %v", err)
	}
	if err := c.err(); err != nil {
		t.Fatal(err)
	}
	if err := c.uniqueLocals(); err != nil {
		t.Fatal(err)
	}
	if change != nil {
		change(c)
	}
	return c, flowSharedFunctions(c)
}

// flowLines writes simple statements, one on each line and without their blocks.
func flowLines(list []ast.Stmt) (out []string) {
	exprs := func(es []ast.Expr) string {
		var s []string
		for _, e := range es {
			s = append(s, types.ExprString(e))
		}
		return strings.Join(s, ", ")
	}
	for _, st := range list {
		switch x := st.(type) {
		case *ast.AssignStmt:
			out = append(out, exprs(x.Lhs)+" "+x.Tok.String()+" "+exprs(x.Rhs))
		case *ast.DeclStmt:
			for _, s := range x.Decl.(*ast.GenDecl).Specs {
				v := s.(*ast.ValueSpec)
				var names []ast.Expr
				for _, id := range v.Names {
					names = append(names, id)
				}
				line := "var " + exprs(names)
				if v.Type != nil {
					line += " " + types.ExprString(v.Type)
				}
				if len(v.Values) != 0 {
					line += " = " + exprs(v.Values)
				}
				out = append(out, line)
			}
		case *ast.BlockStmt:
			out = append(out, flowLines(x.List)...)
		case *ast.IfStmt:
			out = append(append(out, "if "+types.ExprString(x.Cond)), flowLines(x.Body.List)...)
		case *ast.EmptyStmt:
		default:
			out = append(out, fmt.Sprintf("%T", st))
		}
	}
	return out
}

func flowBody(c *feCheck, name string) *ast.BlockStmt {
	for _, d := range c.f.file.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok && fn.Name.Name == name {
			return fn.Body
		}
	}
	return nil
}

const flowMapCalls = "func k(x int) (r int) {\n\treturn x\n}\n\nfunc g() (r map[int]int) {\n\treturn nil\n}\n\n"

// TestValueAndOK: v, ok := m[k] stays one statement, and the calls in it run before
// it from left to right.
func TestValueAndOK(t *testing.T) {
	for _, c := range []struct{ name, body, want string }{
		{"declared", "v, ok := m[1]", "v, ok := m[1]"},
		{"assigned", "var v int\n\tvar ok bool\n\tv, ok = m[1]", "var v int; var ok bool; v, ok = m[1]"},
		{"one of them blank", "_, ok := m[1]\n\tv, _ := m[2]", "_, ok := m[1]; v, _ := m[2]"},
		{"both blank", "_, _ = m[1]", "_, _ = m[1]"},
		{"one of them old", "v := 0\n\tv, ok := m[v]", "v := 0; v, ok := m[v]"},
		{"a call in the key", "v, ok := m[k(k(1))]", "$flow1 := k(1); $flow2 := k($flow1); v, ok := m[$flow2]"},
		{"calls in both", "v, ok := g()[k(1)]", "$flow1 := g(); $flow2 := k(1); v, ok := $flow1[$flow2]"},
		{"a call for the map", "i := 1\n\tv, ok := g()[i + 1]", "i := 1; $flow1 := g(); v, ok := $flow1[i + 1]"},
		{"in an if", "if v, ok := m[k(1)]; ok {\n\t\tv = 2\n\t}", "$flow1 := k(1); v, ok := m[$flow1]; if ok; v = 2"},
		// Through new names: no lane gives several values to memory, nor to a var.
		{"var", "var v, ok = m[1]", "$flow1, $flow2 := m[1]; var v = $flow1; var ok = $flow2"},
		{"a shared variable", "v@, ok := m[1]", "$flow1, $flow2 := m[1]; v := $flow1; ok := $flow2"},
		{"a shared variable, assigned", "v@ := 0\n\tvar ok bool\n\tv, ok = m[k(1)]", "v := 0; var ok bool; $flow1 := k(1); $flow2, $flow3 := m[$flow1]; v = $flow2; ok = $flow3"},
	} {
		t.Run(c.name, func(t *testing.T) {
			f, err := flowRewritten(t, flowMapCalls+"func f(m map[int]int) {\n\t"+c.body+"\n}\n", nil)
			if err != nil {
				t.Fatal(err)
			}
			body := flowBody(f, "f")
			if got := strings.Join(flowLines(body.List), "; "); got != c.want {
				t.Errorf("got  %s\nwant %s", got, c.want)
			}
			// New names have the types of the two values.
			ast.Inspect(body, func(n ast.Node) bool {
				if x, ok := n.(*ast.AssignStmt); ok && len(x.Lhs) == 2 && strings.HasPrefix(x.Lhs[0].(*ast.Ident).Name, "$flow") {
					if a, b := feScalar(f.typeOf(x.Lhs[0])), feScalar(f.typeOf(x.Lhs[1])); a != "int" || b != "bool" {
						t.Errorf("the new names have the types %q and %q", a, b)
					}
				}
				return true
			})
			if err := f.everyNodeTyped(); err != nil {
				t.Error(err)
			}
		})
	}
}

// TestValueAndOKRefused: Go does not say whether memory is read before or after a
// call beside it, and the places of several values depend on each other.
func TestValueAndOKRefused(t *testing.T) {
	for _, c := range []struct{ name, body string }{
		{"the map is in a shared variable", "n@ := m\n\tv, ok := n[k(1)]"},
		{"the map is an element", "a := [1]map[int]int{m}\n\tv, ok := a[0][k(1)]"},
		{"the key is in a shared variable", "i@ := 1\n\tv, ok := g()[i]"},
		{"a place that is not a variable", "var a [2]int\n\tvar ok bool\n\ta[0], ok = m[1]"},
		{"a call behind &&", "b := map[bool]int{}\n\tv, ok := b[k(1) == 1 && k(2) == 2]"},
	} {
		t.Run(c.name, func(t *testing.T) {
			f, err := flowRewritten(t, flowMapCalls+"func f(m map[int]int) {\n\t"+c.body+"\n}\n", nil)
			if err == nil {
				t.Errorf("rewritten to %s", strings.Join(flowLines(flowBody(f, "f").List), "; "))
			}
		})
	}
}

// TestCallThroughAnInterfaceNeedsTheHook: such a call runs like any other, but only
// if a lane gives it a meaning. The entity is made as the abstraction lane makes that
// of an interface's method: kind method, and a declaration without a receiver.
func TestCallThroughAnInterfaceNeedsTheHook(t *testing.T) {
	const src = "func m(x int) (r int) {\n\treturn x\n}\n\nfunc f() (r int) {\n\treturn 1 + m(2)\n}\n"
	of := func(c *feCheck) { c.pkg["m"].kind = "method" }
	old := feLowerings.Through
	defer func() { feLowerings.Through = old }()

	feLowerings.Through = nil
	if c, err := flowRewritten(t, src, of); err == nil {
		t.Errorf("without the hook: rewritten to %s", strings.Join(flowLines(flowBody(c, "f").List), "; "))
	}
	if _, err := flowRewritten(t, src, nil); err != nil {
		t.Errorf("an ordinary call needs no hook: %v", err)
	}
	feLowerings.Through = func(r *jumpRun, x *ast.CallExpr, _ *feEntity, _, in jumpState) (jumpState, bool) {
		r.stop(r.fail(x.Pos(), "not reached: nothing is lowered here"))
		return in, false
	}
	c, err := flowRewritten(t, src, of)
	if err != nil {
		t.Fatalf("with the hook: %v", err)
	}
	list := flowBody(c, "f").List
	call, ok := list[0].(*ast.AssignStmt)
	if len(list) != 2 || !ok || call.Tok != token.DEFINE || !slices.Equal(flowLines(list[:1]), []string{"$flow1 := m(2)"}) {
		t.Errorf("with the hook: rewritten to %s", strings.Join(flowLines(list), "; "))
	}
}
