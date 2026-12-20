package front

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func load(t *testing.T, body string) (*Program, error) {
	t.Helper()
	return LoadFilesForArch(map[string][]byte{"test.go": []byte("package test\n" + body)}, runtime.GOARCH)
}

func mustLoad(t *testing.T, source string) Function {
	t.Helper()
	p, err := load(t, source)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != 1 {
		t.Fatalf("got %d functions, want 1", len(p.Functions))
	}
	return p.Functions[0]
}

func visit(e *Expr, f func(*Expr)) {
	f(e)
	for _, arg := range e.Args {
		visit(arg, f)
	}
}

func find(e *Expr, op string) []*Expr {
	var matches []*Expr
	visit(e, func(part *Expr) {
		if part.Op == op {
			matches = append(matches, part)
		}
	})
	return matches
}

func TestTimeoutExamples(t *testing.T) {
	for _, name := range []string{"broken", "fixed"} {
		t.Run(name, func(t *testing.T) {
			p, err := Load(filepath.Join("..", "..", "..", "examples", "timeout", name))
			if err != nil {
				t.Fatal(err)
			}
			if p.Package != "timeout" || len(p.Files) != 1 || p.Files[0] != "timeout.go" || len(p.Functions) != 1 {
				t.Fatalf("wrong source selection: %#v", p)
			}
			f := p.Functions[0]
			if f.Name != "Timeout" || len(f.Inputs) != 1 || f.Inputs[0].Width != 64 || !f.Inputs[0].Signed || len(f.Assumptions) != 1 {
				t.Fatalf("unexpected signature: %#v", f)
			}
			counts := map[string]int{}
			for _, g := range f.Goals {
				counts[g.Reason]++
				if g.ModelBoundary != strings.HasPrefix(g.Reason, "outside finite specification arithmetic:") {
					t.Errorf("wrong goal classification: %#v", g)
				}
				if g.Position.Line <= 0 || g.Position.Filename != "timeout.go" {
					t.Errorf("goal lost source position: %v", g.Position)
				}
			}
			want := 1
			if name == "fixed" {
				want = 2
			}
			if counts["postcondition"] != 3*want || counts["integer overflow: mul"] != want ||
				counts["outside finite specification arithmetic: mul"] != want {
				t.Errorf("goals: %v", counts)
			}
		})
	}
}

func TestPathAndReturnState(t *testing.T) {
	f := mustLoad(t, `
// @ requires x >= 0
// @ ensures r == x
func F(x int8) (r int8) {
   if x > 0 { x-- } else { return x }
   if y := x; y >= 0 {
      { x := y + 1; r = x }
   }
   return
}`)
	if len(f.Goals) != 5 {
		t.Fatalf("got %d goals", len(f.Goals))
	}
	for _, g := range f.Goals {
		if g.Reason == "postcondition" {
			eqs := find(g.Condition, "eq")
			if len(eqs) != 1 || eqs[0].Args[1] != f.Inputs[0] {
				t.Fatalf("postcondition did not refer to the original argument: %#v", eqs)
			}
		} else if len(find(g.Condition, "gt")) == 0 {
			t.Fatalf("guard lost branch path: %#v", g.Condition)
		}
	}
}

func TestCheckedShortCircuit(t *testing.T) {
	f := mustLoad(t, `
// @ ensures (take ==> r == uint8(x)) && (!take ==> r == 0)
func F(take bool, x int64) (r uint8) {
   if take && x+1 > 0 {
      return uint8(x)
   }
   return 0
}`)
	foundAdd := false
	for _, g := range f.Goals {
		if g.Reason == "integer overflow: add" {
			a := g.Condition
			// !(take && !addfits(x, 1))
			if a.Op != "not" || a.Args[0].Op != "and" || a.Args[0].Args[0] != f.Inputs[0] || len(find(a, "addfits")) != 1 {
				t.Fatalf("wrong short-circuit guard: %#v", a)
			}
			foundAdd = true
			break
		}
	}
	if !foundAdd {
		t.Fatal("no runtime add overflow goal")
	}
	var convs int
	for _, g := range f.Goals {
		for _, e := range find(g.Condition, "convfits") {
			convs++
			if e.Args[0] != f.Inputs[1] || e.Args[1].Width != 8 || e.Args[1].Signed {
				t.Errorf("unexpected conversion guard: %#v", e)
			}
		}
	}
	if convs != 3 {
		t.Errorf("found %d runtime/contract conversions, want 3", convs)
	}
}

func TestAssignmentIsParallel(t *testing.T) {
	f := mustLoad(t, `
// @ ensures a == y && b == x
func Swap(x, y int) (a, b int) {
   a, b = x, y
   a, b = b, a
   return
}`)
	eqs := find(f.Goals[0].Condition, "eq")
	if len(eqs) != 2 || eqs[0].Args[0] != f.Inputs[1] || eqs[1].Args[0] != f.Inputs[0] {
		t.Fatalf("return values weren't assigned in parallel: %#v", eqs)
	}
}

func TestRefusalNeverReturnsPartialProgram(t *testing.T) {
	for _, tc := range []struct{ name, source, why string }{
		{"missing", "func F(x int) (r int) { return x }", "lacks a postcondition"},
		{"loop break", "// @ ensures r == x\nfunc F(x int) (r int) { for x > 0 { x--; break }; return x }", "unsupported statement"},
		{"trusted", "// @ trusted\n// @ ensures r == x\nfunc F(x int) (r int) { return x }", "unsupported contract clause"},
		{"dynamic narrowing in requires", "// @ requires int8(x) > 0\n// @ ensures r > 0\nfunc F(x int) (r int) { return x }", "dynamic checked operation"},
		{"global state", "var x int\n// @ ensures r > 0\nfunc F() (r int) { return x }", "unsupported package declaration"},
		{"body annotation", "// @ ensures r > 0\nfunc F() (r int) {\n// @ assume false\nreturn 1\n}", "annotation outside"},
		{"external call", "import \"time\"\n// @ ensures r > 0\nfunc F(x time.Duration) (r int64) { return x.Nanoseconds() }", "ordinary calls"},
		{"dynamic shift", "// @ ensures r > 0\nfunc F(x int) (r int) { return x<<2 }", "unsupported binary operation"},
		{"requires division", "// @ requires x/2 > 0\n// @ ensures r > 0\nfunc F(x int) (r int) { return x }", "dynamic division and remainder"},
		{"embedded comment", "// @ ensures r > 0 // && false\nfunc F(x int) (r int) { return x }", "comments inside a contract"},
		{"folded unsupported", "// @ ensures r > 0\nfunc F() (r int) { return 1<<8 }", "unsupported constant syntax"},
		{"real typechecking", "// @ ensures r == x\nfunc F(x int8) (r int8) { return x + 300 }", "overflows"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := load(t, tc.source)
			if p != nil || err == nil || !strings.Contains(err.Error(), tc.why) {
				t.Fatalf("got (%#v, %v), want refusal mentioning %q", p, err, tc.why)
			}
		})
	}
}

func TestBuildSelectedSnapshot(t *testing.T) {
	dir := t.TempDir()
	for name, contents := range map[string]string{
		"ordinary.go":      "package p\n// @ ensures r == 0\nfunc F() (r int) { return }",
		"special.go":       "//go:build goproof_unused_tag\n\npackage wrong",
		"ordinary_test.go": "not a Go file",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p, err := Load(dir)
	if err != nil || len(p.Files) != 1 || p.Files[0] != "ordinary.go" {
		t.Fatalf("invalid build selection: (%#v, %v)", p, err)
	}
	if p, err = LoadFilesForArch(map[string][]byte{"ordinary.go": []byte("package p")}, "not-an-arch"); p != nil || err == nil {
		t.Fatalf("accepted unsupported int size: (%#v, %v)", p, err)
	}
}

func TestRankingAndOtherOutOfScopeExamples(t *testing.T) {
	for _, example := range []string{"ranking", "samples/trusted", "samples/unsupported"} {
		t.Run(example, func(t *testing.T) {
			p, err := Load(filepath.Join("..", "..", "..", "examples", example))
			if p != nil || err == nil {
				t.Fatalf("source outside fragment unexpectedly lowered: (%#v, %v)", p, err)
			}
		})
	}
}

func TestImplicationPrecedence(t *testing.T) {
	f := mustLoad(t, `
// @ ensures a || b ==> c && a ==> r
func F(a, b, c bool) (r bool) { return c }`)
	// Equivalent to !(a||b) || (!(c&&a) || r), with no path antecedent.
	e := f.Goals[0].Condition
	if e.Op != "or" || e.Args[0].Op != "not" || e.Args[0].Args[0].Op != "or" ||
		e.Args[1].Op != "or" || e.Args[1].Args[0].Op != "not" || e.Args[1].Args[0].Args[0].Op != "and" ||
		e.Args[1].Args[1] != f.Inputs[2] {
		t.Fatalf("unexpected implication grouping: %#v", e)
	}
}
