package nativegobra_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// decideFlow runs one file as a package of its own. The answer is "proved",
// "undecided" with the reason, or the sites of all errors with Gobra's ids.
func decideFlow(t *testing.T, path string, include []string) (answer, reason string) {
	t.Helper()
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	for i, d := range include {
		include[i] = filepath.Join(filepath.Dir(path), d)
	}
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: filepath.Base(path), Src: src}}, front.PackageOptions{Include: include})
	var sites []string
	site := func(file string, line int, id string) {
		sites = append(sites, filepath.Base(file)+":"+strconv.Itoa(line)+" "+id)
	}
	var typed *front.RawTypeErrors
	var parsed *front.RawParseErrors
	switch {
	case errors.As(err, &parsed):
		for _, d := range parsed.Diagnostics() {
			site(d.Position.Filename, d.Position.Line, "parser_error")
		}
	case errors.As(err, &typed):
		for _, d := range typed.Diagnostics() {
			site(d.Position.Filename, d.Position.Line, "type_error")
		}
	case err != nil:
		return "undecided", err.Error()
	case len(p.Outside) != 0:
		return "undecided", p.Outside[0].Name + ": " + p.Outside[0].Reason
	default:
		own := 0
		prover := nativegobra.NewProver(p.Functions)
		for _, f := range p.Functions {
			if !f.Imported {
				own++
			}
			out := prover.Prove(context.Background(), f.Name)
			id := nativegobra.GobraError(out)
			switch {
			case out.Status == "proved":
			case id != "" && !f.Imported:
				site(out.Position.Filename, out.Position.Line, id)
			case reason == "":
				reason = f.Name + ": " + out.Status + ": " + out.Reason
			}
		}
		if len(sites) == 0 && reason == "" && own == 0 && !p.NoFunction {
			reason = "nothing says that the package has no function"
		}
	}
	if len(sites) != 0 {
		slices.Sort(sites)
		return strings.Join(slices.Compact(sites), ", "), reason
	}
	if reason != "" {
		return "undecided", reason
	}
	return "proved", ""
}

// TestFlowPinned compares with the annotations of unmodified upstream files.
func TestFlowPinned(t *testing.T) {
	root := filepath.Join("..", "..", "docs", "parity-lanes", "flow")
	b, err := os.ReadFile(filepath.Join(root, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Cases []struct {
			File, Construct, SHA256 string
			Include                 []string
			Sites                   []struct {
				Line int
				Kind string
			}
		}
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Cases) == 0 {
		t.Fatal("no pinned file")
	}
	for _, c := range m.Cases {
		t.Run(c.File, func(t *testing.T) {
			path := filepath.Join(root, "reference", c.File)
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if got := sha256Hex(src); got != c.SHA256 {
				t.Fatalf("the file was changed: sha256 %s", got)
			}
			var want []string
			for _, s := range c.Sites {
				want = append(want, filepath.Base(c.File)+":"+strconv.Itoa(s.Line)+" "+s.Kind)
			}
			slices.Sort(want)
			if len(want) == 0 {
				want = []string{"proved"}
			}
			if got, reason := decideFlow(t, path, c.Include); got != strings.Join(want, ", ") {
				t.Errorf("got %s (%s), want %s", got, reason, strings.Join(want, ", "))
			}
		})
	}
}

// TestFlowControls has our own files. The expectations follow from
// docs/parity-lanes/flow/SEMANTICS.md; Gobra was not run on them. The first line
// of each source is line 3 of the file.
func TestFlowControls(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		ensures   = " postcondition_error:assertion_error"
		requires  = " precondition_error:assertion_error"
		ends      = " function_termination_error"
	)
	for _, c := range []struct{ name, src, want string }{
		// early return
		{"return in a branch", "ensures r >= 0\nensures r == x || r == 0 - x\nfunc abs(x int) (r int) {\n\tif x < 0 {\n\t\treturn 0 - x\n\t}\n\treturn x\n}\n", "proved"},
		{"wrong return in a branch", "ensures r >= 0\nfunc abs(x int) (r int) {\n\tif x < 0 {\n\t\treturn x\n\t}\n\treturn x\n}\n", "f.gobra:3" + ensures},
		{"code after a return does not run", "func f() (r int) {\n\treturn 1\n\tassert false\n}\n", "proved"},
		{"return in a loop", "requires n >= 0\nensures r == n || r == 5\nfunc f(n int) (r int) {\n\tinvariant 0 <= i && i <= n\n\tfor i := 0; i < n; i++ {\n\t\tif i == 5 {\n\t\t\treturn i\n\t\t}\n\t}\n\treturn n\n}\n", "proved"},
		{"a loop with a return forgets the results", "func f(n int) (r int) {\n\tr = 7\n\tfor i := 0; i < n; i++ {\n\t\tif i == 5 {\n\t\t\treturn 1\n\t\t}\n\t}\n\tassert r == 7\n}\n", "f.gobra:10" + assertion},
		{"a loop with a bare return does not", "func f(n int) (r int) {\n\tr = 7\n\tfor i := 0; i < n; i++ {\n\t\tif i == 5 {\n\t\t\treturn\n\t\t}\n\t}\n\tassert r == 7\n}\n", "proved"},
		{"invariants are not checked at a return", "func f(n int) (r int) {\n\tx := 0\n\tinvariant x == 0\n\tfor i := 0; i < n; i++ {\n\t\tx = 1\n\t\treturn x\n\t}\n}\n", "proved"},
		{"return of another kind", "func f() (r int) {\n\tif true {\n\t\treturn true\n\t}\n\treturn 1\n}\n", "f.gobra:5 type_error"},

		{"return in nested loops", "ensures r == 0 || r == 7\nfunc f(n int) (r int) {\n\tfor i := 0; i < n; i++ {\n\t\tfor j := 0; j < n; j++ {\n\t\t\tif i + j == 7 {\n\t\t\t\treturn i + j\n\t\t\t}\n\t\t}\n\t}\n\treturn 0\n}\n", "proved"},
		{"return in nested loops, wrong", "ensures r == 0\nfunc f(n int) (r int) {\n\tfor i := 0; i < n; i++ {\n\t\tfor j := 0; j < n; j++ {\n\t\t\tif i + j == 7 {\n\t\t\t\treturn i + j\n\t\t\t}\n\t\t}\n\t}\n\treturn 0\n}\n", "f.gobra:3" + ensures},
		{"a loop around a loop with a return forgets", "func f(n int) (r int) {\n\tr = 7\n\tfor i := 0; i < n; i++ {\n\t\tfor j := 0; j < n; j++ {\n\t\t\treturn 1\n\t\t}\n\t}\n\tassert r == 7\n}\n", "f.gobra:10" + assertion},
		{"only the early return is wrong", "ensures r == x + 1\nfunc f(x int) (r int) {\n\tif x == 9 {\n\t\treturn 9\n\t}\n\treturn x + 1\n}\n", "f.gobra:3" + ensures},

		// several assignments
		{"swap", "func f(x, y int) {\n\ta, b := x, y\n\ta, b = b, a\n\tassert a == y && b == x\n}\n", "proved"},
		{"swap is not a sequence", "func f(x, y int) {\n\ta, b := x, y\n\ta, b = b, a\n\tassert a == y && b == y\n}\n", "f.gobra:6" + assertion},
		{"one old variable", "func f() {\n\ta := 1\n\ta, b := 2, 3\n\tassert a == 2 && b == 3\n}\n", "proved"},
		{"a value reads a variable assigned before", "func f() {\n\ta := 1\n\ta, b := 2, a\n\tassert b == 1\n}\n", "undecided"},
		{"nothing new", "func f() {\n\ta, b := 1, 2\n\ta, b := 3, 4\n}\n", "f.gobra:5 type_error"},
		{"blank", "func f() {\n\t_, b := 1, 2\n\t_ = b\n\tassert b == 2\n}\n", "proved"},
		{"var of several", "func f() {\n\tvar a, b int\n\tvar c, d = 1, true\n\tassert a == 0 && b == 0 && c == 1 && d\n}\n", "proved"},
		{"results of a call", "ensures a == x && b == x + 1\nfunc two(x int) (a, b int) {\n\treturn x, x + 1\n}\n\nfunc f() {\n\tp, q := two(3)\n\tq, p = two(p)\n\tassert q == 3 && p == 4\n}\n", "proved"},
		{"results of a call, wrong", "ensures a == x\nfunc two(x int) (a, b int) {\n\treturn x, x + 1\n}\n\nfunc f() {\n\tp, q := two(3)\n\tassert p == 3\n\tassert q == 4\n}\n", "f.gobra:11" + assertion},
		{"results returned", "ensures a == x && b == x + 1\nfunc two(x int) (a, b int) {\n\treturn x, x + 1\n}\n\nensures c == 1 && d == 2\nfunc f() (c, d int) {\n\treturn two(1)\n}\n", "proved"},
		{"kinds differ", "func f() {\n\ta, b := 1, true\n\ta, b = b, a\n}\n", "f.gobra:5 type_error"},
		{"operators", "func f(x int) {\n\ty := x\n\ty *= 3\n\tassert y == 3 * x\n\tz := 0 - 7\n\tz /= 2\n\tassert z == 0 - 3\n\tz %= 2\n\tassert z == 0 - 1\n}\n", "proved"},

		// calls in expressions
		{"calls run first", "requires x > 0\nensures r == x + 1\nfunc next(x int) (r int) {\n\treturn x + 1\n}\n\nfunc f() {\n\tassert true\n\ty := next(next(1)) + next(5)\n\tassert y == 9\n\tif next(1) == 2 {\n\t} else {\n\t\tassert false\n\t}\n}\n", "proved"},
		{"requires of a call in an expression", "requires x > 0\nensures r == x + 1\nfunc next(x int) (r int) {\n\treturn x + 1\n}\n\nfunc f() (r int) {\n\treturn 1 + next(0)\n}\n", "f.gobra:10" + requires},
		{"a call that may not run", "requires x > 0\nfunc p(x int) (r bool) {\n\treturn true\n}\n\nfunc f(x int) {\n\tif x > 0 && p(x) {\n\t}\n}\n", "undecided"},
		{"a call after an initializer", "func p(x int) (r bool) {\n\treturn true\n}\n\nfunc f(x int) {\n\tif x = 1; p(x) {\n\t}\n}\n", "undecided"},

		// switch
		{"default comes last", "ensures x == 1 ==> r == 1\nfunc f(x int) (r int) {\n\tswitch x {\n\tdefault:\n\t\treturn 0\n\tcase 1:\n\t\treturn 1\n\t}\n}\n", "proved"},
		{"first case wins", "ensures r == 2\nfunc f() (r int) {\n\tswitch 1 {\n\tcase 1:\n\t\tr = 1\n\tcase 1:\n\t\tr = 2\n\t}\n}\n", "f.gobra:3" + ensures},
		{"the value is read once", "func f(x int) {\n\ty := x\n\tswitch y {\n\tcase 1:\n\t\ty = 2\n\tcase 2:\n\t\ty = 3\n\t}\n\tassert x == 1 ==> y == 2\n}\n", "proved"},
		{"break in a switch in a loop", "func f(x int) {\n\tfor {\n\t\tswitch x {\n\t\tcase 1:\n\t\t\tbreak\n\t\t}\n\t}\n}\n", "undecided"},
		{"break in a switch", "func f(x int) {\n\tswitch x {\n\tcase 1:\n\t\tbreak\n\t}\n}\n", "undecided"},
		{"labelled break out of a loop", "func f(x int) {\nL:\n\tfor {\n\t\tswitch x {\n\t\tcase 1:\n\t\t\tbreak L\n\t\t}\n\t}\n\tassert x == 1\n}\n", "proved"},
		{"a switch in a loop forgets", "func f(n int) {\n\ty := 0\n\tfor i := 0; i < n; i++ {\n\t\tswitch i {\n\t\tcase 3:\n\t\t\ty = 1\n\t\t}\n\t}\n\tassert y == 0\n}\n", "f.gobra:11" + assertion},

		// a package without a function
		{"nothing", "", "proved"},
		{"constants", "const a = b + 1\n\nconst b int = 2\n", "proved"},
		{"undefined name in a constant", "const a = b + 1\n", "f.gobra:3 type_error"},
		{"a constant of its own", "const a = a + 1\n", "f.gobra:3 type_error"},
		{"a constant that leads to a cycle", "const a = b\nconst b = c\nconst c = b\n", "f.gobra:3 type_error, f.gobra:4 type_error, f.gobra:5 type_error"},
		{"a use of a constant with an error", "const a = z\n\nfunc f() (r int) {\n\treturn a\n}\n", "f.gobra:3 type_error"},
		{"a constant that repeats the one above", "const (\n\ta = 1\n\tb\n)\n", "undecided"},
		{"a constant that is not modelled", "const a = \"x\"\n", "undecided"},
		{"such a constant next to a function", "const a = \"x\"\n\nfunc f() {\n}\n", "undecided"},
		{"a name of the rewriting", "func f() {\n\tgoproof_1 := 1\n}\n", "undecided"},

		// recursion
		{"a contract that no call meets", "ensures false\nfunc f() {\n\tf()\n}\n", "proved"},
		{"a cycle of two", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n\tf()\n}\n", "proved"},
		{"a cycle with one bad body", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n}\n", "f.gobra:8" + ensures},
		{"recursion with a wrong contract", "requires n >= 0\nensures r == n + 1\nfunc f(n int) (r int) {\n\tif n == 0 {\n\t\treturn 0\n\t}\n\treturn f(n - 1) + 1\n}\n", "f.gobra:4" + ensures},
		{"a bare measure calls one with a measure", "decreases\nfunc f() {\n\tg(3)\n}\n\ndecreases n\nfunc g(n int) {\n\tf()\n}\n", "f.gobra:10" + ends + ", f.gobra:5" + ends},
		{"a measure of a bool", "decreases b\nfunc f(b bool) {\n}\n", "undecided"},
		{"requires of a recursive call", "requires x > 0\nfunc f(x int) {\n\tf(x - 1)\n}\n", "f.gobra:5" + requires},
		{"a measure that decreases", "requires n >= 0\nensures r == n\ndecreases n\nfunc f(n int) (r int) {\n\tif n == 0 {\n\t\treturn 0\n\t}\n\treturn f(n - 1) + 1\n}\n", "proved"},
		{"a measure without a bound", "decreases n\nfunc f(n int) {\n\tif n != 0 {\n\t\tf(n - 1)\n\t}\n}\n", "f.gobra:6" + ends},
		{"a measure that stays", "decreases n\nfunc f(n int) {\n\tf(n)\n}\n", "f.gobra:5" + ends},
		{"the measure is that of the entry", "requires n >= 0\ndecreases n\nfunc f(n int) {\n\tif n > 0 {\n\t\tn = n + 5\n\t\tf(n - 1)\n\t}\n}\n", "f.gobra:8" + ends},
		{"a bare measure in a cycle", "decreases\nfunc f() {\n\tf()\n}\n", "f.gobra:5" + ends},
		{"a callee that promises nothing", "func g() {\n}\n\ndecreases\nfunc f() {\n\tg()\n}\n", "f.gobra:8" + ends},
		{"a callee that promises to end", "decreases\nfunc g() {\n}\n\ndecreases\nfunc f() {\n\tg()\n}\n", "proved"},
		{"termination comes before requires", "requires x == 1\ndecreases x\nfunc f(x int) {\n\tf(2)\n}\n", "f.gobra:6" + ends},
		{"a cycle through a function that is refused", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n\tvar x int8\n\tf()\n}\n", "undecided"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "f.gobra")
			if err := os.WriteFile(path, []byte("package main\n\n"+c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if got, reason := decideFlow(t, path, nil); got != c.want {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}

// TestFlowImports has packages of several directories. Every id is reported at
// the import, on line 3 of main.gobra.
func TestFlowImports(t *testing.T) {
	for _, c := range []struct {
		name  string
		files map[string]string
		want  string
	}{
		{"missing, no qualifier", map[string]string{"main.gobra": "import \"nowhere\"\n"}, "main.gobra:3 parser_error"},
		{"missing, a qualifier", map[string]string{"main.gobra": "import n \"nowhere\"\n"}, "main.gobra:3 type_error"},
		{"missing, unqualified", map[string]string{"main.gobra": "import . \"nowhere\"\n"}, "main.gobra:3 type_error"},
		{"only the parser error counts", map[string]string{"main.gobra": "import \"nowhere\"\nimport n \"nowhere\"\n"}, "main.gobra:3 parser_error"},
		{"the package itself is not typed", map[string]string{"main.gobra": "import n \"nowhere\"\n\nconst a = b\n"}, "main.gobra:3 type_error"},
		{"missing one level down", map[string]string{"main.gobra": "import \"p\"\n", "p/p.gobra": "import \"nowhere\"\n"}, "main.gobra:3 type_error"},
		{"imports itself", map[string]string{"main.gobra": "import \"p\"\n", "p/p.gobra": "import \"p\"\n"}, "main.gobra:3 type_error"},
		{"type error in a contract", map[string]string{"main.gobra": "import \"p\"\n\nconst a = b\n", "p/p.gobra": "ensures nope\nfunc g() {\n}\n"}, "main.gobra:3 type_error, main.gobra:5 type_error"},
		{"type error in a body only", map[string]string{"main.gobra": "import \"p\"\n", "p/p.gobra": "func g() {\n\tx = 1\n}\n"}, "undecided"},
		{"a stub of Gobra's", map[string]string{"main.gobra": "import \"fmt\"\n"}, "undecided"},
		{"constants only", map[string]string{"main.gobra": "import \"p\"\n\nconst a = p.b\n", "p/p.gobra": "const b = 1\n"}, "proved"},
		{"a path with dots", map[string]string{"main.gobra": "import q \"example.com/p-1\"\n\nfunc f() {\n\tassert q.b == 1\n}\n", "example.com/p-1/p.gobra": "const b = 1\n"}, "proved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, src := range c.files {
				path := filepath.Join(dir, name)
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				clause := "p"
				if name == "main.gobra" {
					clause = "main"
				}
				if err := os.WriteFile(path, []byte("package "+clause+"\n\n"+src), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if got, reason := decideFlow(t, filepath.Join(dir, "main.gobra"), []string{"."}); got != c.want {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}
