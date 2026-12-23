package nativegobra_test

import (
	"context"
	"encoding/json"
	"errors"
	"maps"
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
			Needs                   map[string]string // the files of imported packages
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
			for file, sum := range c.Needs {
				src, err := os.ReadFile(filepath.Join(root, "reference", file))
				if err != nil {
					t.Fatal(err)
				}
				if got := sha256Hex(src); got != sum {
					t.Fatalf("%s was changed: sha256 %s", file, got)
				}
			}
			var want []string
			for _, s := range c.Sites {
				want = append(want, filepath.Base(c.File)+":"+strconv.Itoa(s.Line)+" "+s.Kind)
			}
			slices.Sort(want)
			if len(want) == 0 {
				want = []string{"proved"}
			}
			got, reason := decideFlow(t, path, c.Include)
			// An annotation without a second part accepts every reason.
			sites := strings.Split(got, ", ")
			for i, site := range sites {
				if bare, _, _ := strings.Cut(site, " "); slices.ContainsFunc(want, func(w string) bool {
					return strings.HasPrefix(w, bare+" ") && !strings.Contains(strings.TrimPrefix(w, bare+" "), ":") && strings.HasPrefix(site, w+":")
				}) {
					sites[i], _, _ = strings.Cut(site[len(bare)+1:], ":")
					sites[i] = bare + " " + sites[i]
				}
			}
			slices.Sort(sites)
			if !slices.Equal(slices.Compact(sites), want) {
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
		{"break in a switch", "func f(x int) {\n\tswitch x {\n\tcase 1:\n\t\tbreak\n\t}\n}\n", "undecided|f.gobra:6 type_error"},
		{"labelled break out of a loop", "func f(x int) {\nL:\n\tfor {\n\t\tswitch x {\n\t\tcase 1:\n\t\t\tbreak L\n\t\t}\n\t}\n\tassert x == 1\n}\n", "proved"},
		{"a switch in a loop forgets", "func f(n int) {\n\ty := 0\n\tfor i := 0; i < n; i++ {\n\t\tswitch i {\n\t\tcase 3:\n\t\t\ty = 1\n\t\t}\n\t}\n\tassert y == 0\n}\n", "f.gobra:11" + assertion},

		// a package without a function
		{"nothing", "", "proved"},
		{"constants", "const a = b + 1\n\nconst b int = 2\n", "proved"},
		{"undefined name in a constant", "const a = b + 1\n", "f.gobra:3 type_error"},
		{"a constant of its own", "const a = a + 1\n", "f.gobra:3 type_error"},
		{"a constant that leads to a cycle", "const a = b\nconst b = c\nconst c = b\n", "f.gobra:3 type_error, f.gobra:4 type_error, f.gobra:5 type_error"},
		{"a use of a constant with an error", "const a = z\n\nfunc f() (r int) {\n\treturn a\n}\n", "f.gobra:3 type_error"},
		{"a constant that repeats the one above", "const (\n\ta = 1\n\tb\n)\n", "undecided|proved"},
		{"a constant that is not modelled", "const a = \"x\"\n", "undecided|proved"},
		{"such a constant next to a function", "const a = \"x\"\n\nfunc f() {\n}\n", "undecided|proved"},
		{"a name of the rewriting", "func f() {\n\tgoproof_1 := 1\n}\n", "undecided|proved"},

		// recursion
		{"a contract that no call meets", "ensures false\nfunc f() {\n\tf()\n}\n", "proved"},
		{"a cycle of two", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n\tf()\n}\n", "proved"},
		{"a cycle with one bad body", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n}\n", "f.gobra:8" + ensures},
		{"recursion with a wrong contract", "requires n >= 0\nensures r == n + 1\nfunc f(n int) (r int) {\n\tif n == 0 {\n\t\treturn 0\n\t}\n\treturn f(n - 1) + 1\n}\n", "f.gobra:4" + ensures},
		{"a bare measure calls one with a measure", "decreases\nfunc f() {\n\tg(3)\n}\n\ndecreases n\nfunc g(n int) {\n\tf()\n}\n", "f.gobra:10" + ends + ", f.gobra:5" + ends},
		{"a measure of a bool", "decreases b\nfunc f(b bool) {\n}\n", "undecided|proved"},
		{"requires of a recursive call", "requires x > 0\nfunc f(x int) {\n\tf(x - 1)\n}\n", "f.gobra:5" + requires},
		{"a measure that decreases", "requires n >= 0\nensures r == n\ndecreases n\nfunc f(n int) (r int) {\n\tif n == 0 {\n\t\treturn 0\n\t}\n\treturn f(n - 1) + 1\n}\n", "proved"},
		{"a measure without a bound", "decreases n\nfunc f(n int) {\n\tif n != 0 {\n\t\tf(n - 1)\n\t}\n}\n", "f.gobra:6" + ends},
		{"a measure that stays", "decreases n\nfunc f(n int) {\n\tf(n)\n}\n", "f.gobra:5" + ends},
		{"the measure is that of the entry", "requires n >= 0\ndecreases n\nfunc f(n int) {\n\tif n > 0 {\n\t\tn = n + 5\n\t\tf(n - 1)\n\t}\n}\n", "f.gobra:8" + ends},
		{"a bare measure in a cycle", "decreases\nfunc f() {\n\tf()\n}\n", "f.gobra:5" + ends},
		{"a callee that promises nothing", "func g() {\n}\n\ndecreases\nfunc f() {\n\tg()\n}\n", "f.gobra:8" + ends},
		{"a callee that promises to end", "decreases\nfunc g() {\n}\n\ndecreases\nfunc f() {\n\tg()\n}\n", "proved"},
		{"termination comes before requires", "requires x == 1\ndecreases x\nfunc f(x int) {\n\tf(2)\n}\n", "f.gobra:6" + ends},
		{"a cycle through a function that is refused", "ensures false\nfunc f() {\n\tg()\n}\n\nensures false\nfunc g() {\n\tvar x float64\n\tf()\n}\n", "undecided|proved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "f.gobra")
			if err := os.WriteFile(path, []byte("package main\n\n"+c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if got, reason := decideFlow(t, path, nil); !flowAnswer(got, c.want) {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}

// TestFlowRange has ranges over slices and arrays, which only the shared path
// reads. The expectations follow from docs/parity-lanes/flow/SEMANTICS.md.
func TestFlowRange(t *testing.T) {
	const (
		assertion   = " assert_error:assertion_error"
		established = " invariant_establishment_error:assertion_error"
		read        = " no_permission_to_range_expression:permission_error"
	)
	for _, c := range []struct{ name, src, want string }{
		{"the index is in range", "func f(x [3]int) {\n\tfor i := range x {\n\t\tassert 0 <= i && i < 3\n\t}\n}\n", "proved"},
		{"the value is that at the index", "func f(x [3]int) {\n\tfor i, v := range x {\n\t\tassert v == x[i]\n\t}\n}\n", "proved"},
		{"the value is not another", "func f(x [3]int) {\n\tfor _, v := range x {\n\t\tassert v == x[0]\n\t}\n}\n", "f.gobra:5" + assertion},
		{"the array is copied", "func f(x [3]int) {\n\tfor i, v := range x {\n\t\tx[2] = 7\n\t\tassert i == 2 ==> v == 7\n\t}\n}\n", "f.gobra:6" + assertion},
		{"a changed index is set again", "func f(x [3]int) {\n\tfor i := range x with n {\n\t\tassert i == n\n\t\ti = 0\n\t}\n}\n", "proved"},
		{"the count at the end", "func f(x [3]int) {\n\ts := 0\n\tinvariant s == n\n\tfor _ := range x with n {\n\t\ts += 1\n\t}\n\tassert s == 3\n}\n", "proved"},
		{"after a break the count is not known", "func f(x [3]int) {\n\ts := 0\n\tinvariant s == n\n\tfor _ := range x with n {\n\t\tbreak\n\t}\n\tassert s == 3\n}\n", "f.gobra:9" + assertion},
		{"continue goes to the next", "func f(x [3]int) {\n\ts := 0\n\tinvariant s == n\n\tfor _ := range x with n {\n\t\ts += 1\n\t\tcontinue\n\t}\n\tassert s == 3\n}\n", "proved"},
		{"continue to a label", "func f(x [3]int) {\n\ts := 0\nL:\n\tinvariant s == n\n\tfor _ := range x with n {\n\t\ts += 1\n\t\tfor {\n\t\t\tcontinue L\n\t\t}\n\t}\n\tassert s == 3\n}\n", "proved"},
		{"nothing to range over, any index", "func f(x [0]int) {\n\tinvariant i == 0\n\tfor i := range x {\n\t}\n}\n", "f.gobra:4" + established},
		{"nothing to range over, the counter is the index", "func f(x [0]int) {\n\tinvariant i == n\n\tfor i := range x with n {\n\t}\n}\n", "proved"},
		{"nothing to range over, variables keep their values", "func f(x [0]int) {\n\ti := 5\n\tfor i = range x {\n\t}\n\tassert i == 5\n}\n", "proved"},
		{"the last index stays", "func f(x [3]int) {\n\ti := 5\n\tfor i = range x {\n\t}\n\tassert 0 <= i\n}\n", "f.gobra:7" + assertion},
		{"a loop forgets the variables of a range", "func f(x [3]int, b bool) {\n\ti := 5\n\tfor b {\n\t\tfor i = range x {\n\t\t}\n\t}\n\tassert i == 5\n}\n", "f.gobra:9" + assertion},
		{"a slice without permission", "func f(x []int) {\n\tfor _, v := range x {\n\t}\n}\n", "f.gobra:4 assignment_error:permission_error"},
		{"a slice, permission not kept", "requires acc(x)\nfunc f(x []int) {\n\tfor _, v := range x {\n\t}\n}\n", "f.gobra:5" + read},
		{"a slice, only the index", "func f(x []int) {\n\tfor i := range x {\n\t\tassert i < len(x)\n\t}\n}\n", "proved"},
		{"places where Gobra and Go differ", "func f(x [3]int, y [3]int) {\n\ti := 0\n\tfor i, y[i] = range x {\n\t}\n}\n", "undecided"},
		{"an integer", "func f(x int) {\n\tfor i := range x {\n\t}\n}\n", "f.gobra:4 type_error"},
		{"a value of another type", "func f(x [3]int) {\n\tvar b bool\n\tfor _, b = range x {\n\t}\n}\n", "f.gobra:5 type_error"},
		{"the variables end with the loop", "func f(x [3]int) {\n\tfor i := range x {\n\t}\n\tassert i == 0\n}\n", "f.gobra:6 type_error"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "f.gobra")
			if err := os.WriteFile(path, []byte("package main\n\n"+c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if got, reason := decideFlow(t, path, nil); !flowAnswer(got, c.want) {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}

// TestFlowOutline has outlines and before. The expectations follow from
// docs/parity-lanes/flow/SEMANTICS.md.
func TestFlowOutline(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		ensures   = " postcondition_error:assertion_error"
		requires  = " precondition_error:assertion_error"
		ends      = " function_termination_error"
	)
	flowTable(t, [][3]string{
		{"what ensures says is known", "func f() {\n\tx := 2\n\trequires x > 0\n\tensures x > 3\n\toutline (\n\t\tx += 3\n\t)\n\tassert x > 3\n}\n", "proved"},
		{"nothing else is known", "func f() {\n\tx := 2\n\trequires x == 2\n\tensures x > 3\n\toutline (\n\t\tx += 3\n\t)\n\tassert x == 5\n}\n", "f.gobra:10" + assertion},
		{"the body knows only requires", "func f() {\n\tx := 2\n\tensures x == 3\n\toutline (\n\t\tx += 1\n\t)\n}\n", "f.gobra:5" + ensures},
		{"requires is checked before", "func f(x int) {\n\trequires x > 0\n\toutline (\n\t\tassert x != 0\n\t)\n}\n", "f.gobra:4" + requires},
		{"a variable that is only read stays", "func f() {\n\tx, y := 1, 2\n\tensures x == y + 1\n\toutline (\n\t\tx = y + 1\n\t)\n\tassert x == 3 && y == 2\n}\n", "proved"},
		{"a variable that is declared inside", "func f() {\n\tensures x >= 5\n\toutline (\n\t\tx := 10\n\t)\n\tassert x >= 5\n}\n", "proved"},
		{"before", "func f(y int) {\n\tx := y\n\tensures x == before(x) + 1\n\toutline (\n\t\tx += 1\n\t)\n\tassert x == y + 1\n}\n", "proved"},
		{"before, wrong", "func f(y int) {\n\tx := y\n\tensures x == before(x) + 2\n\toutline (\n\t\tx += 1\n\t)\n}\n", "f.gobra:5" + ensures},
		{"one in another", "func f() {\n\tx := 2\n\trequires x > 0\n\tensures x > 3\n\toutline (\n\t\tx += 1\n\t\trequires x > 1\n\t\tensures x > 2\n\t\toutline (\n\t\t\tx += 1\n\t\t)\n\t\tx += 1\n\t)\n\tassert x > 3\n}\n", "proved"},
		{"a loop around it forgets", "func f(n int) {\n\tx := 2\n\tfor i := 0; i < n; i++ {\n\t\toutline (\n\t\t\tx = 3\n\t\t)\n\t}\n\tassert x == 2\n}\n", "f.gobra:10" + assertion},
		{"it promises nothing, the function does", "decreases\nfunc f() {\n\tx := 1\n\toutline (\n\t\tx = 2\n\t)\n}\n", "f.gobra:6" + ends},
		{"both promise to end", "decreases\nfunc f() {\n\tx := 1\n\tdecreases\n\toutline (\n\t\tx = 2\n\t)\n}\n", "proved"},
		// P6 to P8 of docs/parity-lanes/review/PROOFS2.md.
		{"ensures has no value by itself", "requires acc(x)\nfunc f(x *int) {\n\trequires acc(x, 1/2)\n\tensures *x == *x\n\toutline (\n\t\ty := 1\n\t)\n}\n", "f.gobra:6 contract_not_well_formed:permission_error"},
		{"ensures has a value by itself", "requires acc(x)\nfunc f(x *int) {\n\trequires acc(x, 1/2)\n\tensures acc(x, 1/2) && *x == *x\n\toutline (\n\t\ty := 1\n\t)\n}\n", "proved"},
		{"ensures divides by what the body assigns", "func f() {\n\tx := 1\n\trequires x == 1\n\tensures 4 / x == 4\n\toutline (\n\t\tx = 1\n\t)\n}\n", "undecided|f.gobra:6 contract_not_well_formed:division_by_zero"},
		{"an outline in a function that is assumed to end", "decreases _\nfunc f() {\n\toutline (\n\t\tx := 1\n\t)\n}\n", "proved"},
		{"several results of another form", "func two() (a, b int) {\n\treturn 1, 2\n}\n\nfunc f() {\n\tvar p, q perm\n\tp, q = two()\n}\n", "undecided"},
		{"a cycle through an outline", "ensures false\nfunc f() {\n\tensures false\n\toutline (\n\t\tf()\n\t)\n}\n", "undecided"},
		{"a break out of it", "func f() {\n\tfor {\n\t\toutline (\n\t\t\tbreak\n\t\t)\n\t}\n}\n", "f.gobra:6 type_error"},
		{"a return in it", "func f() {\n\toutline (\n\t\treturn\n\t)\n}\n", "f.gobra:5 type_error"},
	})
}

// TestFlowDefer has deferred calls. Without a heap, all that shows is when their
// requires is checked and with which arguments.
func TestFlowDefer(t *testing.T) {
	const (
		ensures  = " postcondition_error:assertion_error"
		requires = " precondition_error:assertion_error"
		ends     = " function_termination_error"
	)
	const g = "requires x > 0\nfunc g(x int) {\n}\n\n" // lines 3 to 6
	flowTable(t, [][3]string{
		{"arguments are read at the statement", g + "func f() {\n\tx := 1\n\tdefer g(x)\n\tx = 0\n}\n", "proved"},
		{"requires fails", g + "func f() {\n\tx := 0\n\tdefer g(x)\n\tx = 1\n}\n", "f.gobra:9" + requires},
		{"it also runs after a return", g + "func f(b bool) {\n\tdefer g(0)\n\tif b {\n\t\treturn\n\t}\n\tassume false\n}\n", "f.gobra:8" + requires},
		{"a statement that is not reached", g + "func f(b bool) {\n\tif b {\n\t\treturn\n\t}\n\tdefer g(1)\n}\n", "proved"},
		{"one that may not be reached", g + "func f(b bool) {\n\tif b {\n\t\tdefer g(1)\n\t}\n}\n", "proved"},
		{"the last comes first", "ensures false\nfunc never() {\n\tfor {\n\t}\n}\n\n" + g + "func f() {\n\tdefer g(0)\n\tdefer never()\n}\n", "proved"},
		{"not the first", "ensures false\nfunc never() {\n\tfor {\n\t}\n}\n\n" + g + "func f() {\n\tdefer never()\n\tdefer g(0)\n}\n", "f.gobra:15" + requires},
		{"results are assigned before", g + "ensures r == 2\nfunc f() (r int) {\n\tdefer g(1)\n\treturn 2\n}\n", "proved"},
		{"ensures is still checked", g + "ensures r == 2\nfunc f() (r int) {\n\tdefer g(1)\n\treturn 3\n}\n", "f.gobra:7" + ensures},
		{"in a loop", g + "func f(b bool) {\n\tfor b {\n\t\tdefer g(1)\n\t}\n}\n", "undecided"},
		{"two on one line", g + "func f() {\n\tdefer g(1); defer g(2)\n}\n", "undecided"},
		{"a cycle through a deferred call", "decreases\nfunc f() {\n\tdefer f()\n}\n", "f.gobra:5" + ends},
		{"something that is no call of a function", "func f(x int) {\n\tdefer x\n}\n", "undecided"},
	})
}

// TestFlowAllocations has allocations inside larger expressions, which run like
// calls: arguments first, from left to right. The expectations follow from
// Desugar.scala:2676 (&T{..}), 2929 (make), 2955 (new), 3225 and 3296 (literals).
func TestFlowAllocations(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		requires  = " precondition_error:assertion_error"
	)
	const types = "type T struct {\n\tv int\n}\n\ntype N struct {\n\tt *T\n\tn int\n}\n\n"               // lines 3 to 11
	const next = "requires x > 0\nensures r == x + 1\nfunc next(x int) (r int) {\n\treturn x + 1\n}\n\n" // six lines
	flowTable(t, [][3]string{
		{"two in one call differ", types + "requires p != q\nfunc g(p, q *T) {\n}\n\nfunc f() {\n\tg(&T{1}, &T{1})\n}\n", "proved"},
		{"two in one call are not equal", types + "requires p == q\nfunc g(p, q *T) {\n}\n\nfunc f() {\n\tg(&T{1}, &T{1})\n}\n", "f.gobra:17" + requires},
		{"two new in one call differ", "requires p != q\nfunc g(p, q *int) {\n}\n\nfunc f() {\n\tg(new(int), new(int))\n}\n", "proved"},
		{"a literal inside a literal keeps its values", types + "func f() {\n\tx := &N{t: &T{3}, n: 4}\n\tassert x.t.v == 3 && x.n == 4\n}\n", "proved"},
		{"a literal inside a literal has no other values", types + "func f() {\n\tx := &N{t: &T{3}, n: 4}\n\tassert x.t.v == 4\n}\n", "f.gobra:14" + assertion},
		{"a literal inside a literal without &", types + "func f() {\n\tx := N{&T{3}, 4}\n\tassert x.t.v == 3 && x.n == 4\n}\n", "proved"},
		{"returned", types + "ensures acc(r) && r.v == 1\nfunc f() (r *T) {\n\treturn &T{1}\n}\n", "proved"},
		{"given to a field", types + "func f() {\n\tx := &N{nil, 0}\n\tx.t = &T{2}\n\tassert x.t.v == 2\n}\n", "proved"},
		{"given to two variables", types + "func f() {\n\tx, y := &T{1}, &T{2}\n\tassert x != y && x.v == 1 && y.v == 2\n}\n", "proved"},
		{"calls among the values", types + next + "func f() {\n\tx := &T{next(next(1))}\n\tassert x.v == 3\n}\n", "proved"},
		{"requires of a call among the values", types + next + "func f() {\n\tx := &T{next(0)}\n}\n", "f.gobra:19" + requires},
		{"make in a larger expression", next + "func f() {\n\tn := len(make([]int, next(2))) + 1\n\tassert n == 4\n}\n", "proved"},
		// Gobra evaluates keyed values in the order of the fields, Go in that of the source.
		{"calls among keyed values, in the order of the fields", types + next + "func f() {\n\tx := &N{t: &T{1}, n: next(1)}\n\tassert x.t.v == 1 && x.n == 2\n}\n", "proved"},
		{"calls among keyed values, in another order", types + next + "func f() {\n\tx := &N{n: next(1), t: &T{1}}\n}\n", "undecided"},
		// A name declared with @ holds a reference, so nothing is made or called into it.
		{"a call given to a shared variable", next + "func f() {\n\tx@ := next(1)\n\tx = next(x)\n\tassert x == 3\n}\n", "proved"},
		{"results given to shared variables", "ensures a == 1 && b == 2\nfunc two() (a, b int) {\n\treturn 1, 2\n}\n\nfunc f() {\n\tvar x@, y@ int\n\tx, y = two()\n\tassert x == 1 && y == 2\n}\n", "proved"},
		{"an allocation given to a shared variable", types + "func f() {\n\tx@ := &T{1}\n\tx = &T{2}\n\tassert x.v == 2\n}\n", "proved"},
		{"behind &&", "func f(b bool) {\n\tif b && new(int) != nil {\n\t}\n}\n", "undecided"},
		{"behind ||", "func f(b bool) {\n\tif b || new(int) != nil {\n\t}\n}\n", "undecided"},
		{"in the condition of a loop", "func f() {\n\tfor new(int) == nil {\n\t}\n}\n", "undecided"},
		{"in the condition of an if", "func f() {\n\tif new(int) == nil {\n\t\tassert false\n\t}\n}\n", "proved"},
		{"in an assertion", "func f() {\n\tassert new(int) != nil\n}\n", "f.gobra:4 type_error"},
	})
}

// TestFlowValueAndOK has v, ok := e for its three forms. An element that is not
// there and an assertion that fails give the zero value (Desugar.scala:2078-2130).
func TestFlowValueAndOK(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		requires  = " precondition_error:assertion_error"
	)
	const next = "requires x > 0\nensures r == x + 1\nfunc next(x int) (r int) {\n\treturn x + 1\n}\n\n" // six lines
	flowTable(t, [][3]string{
		{"a key that is not there", "requires acc(m)\nfunc f(m map[int]int) {\n\tv, ok := m[1]\n\tassert !ok ==> v == 0\n}\n", "undecided|proved"},
		{"a key that may not be there", "requires acc(m)\nfunc f(m map[int]int) {\n\tv, ok := m[1]\n\tassert ok\n}\n", "undecided|f.gobra:6" + assertion},
		{"a value that is not known", "requires acc(m)\nfunc f(m map[int]int) {\n\tv, ok := m[1]\n\tassert v == 0\n}\n", "undecided|f.gobra:6" + assertion},
		{"a map without permission", "func f(m map[int]int) {\n\tv, ok := m[1]\n}\n", "!proved"},
		{"calls run first", next + "requires acc(m)\nfunc f(m map[int]int) {\n\tv, ok := m[next(1)]\n\tw, there := m[2]\n\tassert v == w && ok == there\n}\n", "undecided|proved"},
		{"requires of a call in the key", next + "requires acc(m)\nfunc f(m map[int]int) {\n\tv, ok := m[next(0)]\n}\n", "undecided|f.gobra:11" + requires},
		{"a loop forgets both", "requires acc(m)\nfunc f(m map[int]int, n int) {\n\tv, ok := 7, true\n\tinvariant acc(m)\n\tfor i := 0; i < n; i++ {\n\t\tv, ok = m[i]\n\t}\n\tassert ok\n}\n", "undecided|f.gobra:10" + assertion},
		{"an element of a slice", "requires acc(s)\nrequires len(s) > 0\nfunc f(s []int) {\n\tv, ok := s[0]\n}\n", "undecided|f.gobra:6 type_error"},
		{"the type is right", "func f() {\n\tvar x interface{} = 5\n\tv, ok := x.(int)\n\tassert ok && v == 5\n}\n", "undecided|proved"},
		{"the type is another", "func f() {\n\tvar x interface{} = 5\n\tv, ok := x.(bool)\n\tassert !ok && !v\n}\n", "undecided|proved"},
		{"the type is not known", "func f(x interface{}) {\n\t_, ok := x.(int)\n\tassert ok\n}\n", "undecided|f.gobra:5" + assertion},
		{"a receive without permission", "func f(c chan int) {\n\tv, ok := <-c\n}\n", "!proved"},
	})
}

// TestFlowInterfaceCalls has calls of interface methods in code. What they rest on
// is the contract in the interface and a proof for each type that is used as one.
func TestFlowInterfaceCalls(t *testing.T) {
	const assertion = " assert_error:assertion_error"
	const itf = "type I interface {\n\tensures r >= 1\n\tm() (r int)\n}\n\ntype T int\n\n" // lines 3 to 9
	const right = "ensures r == 5\nfunc (t T) m() (r int) {\n\treturn 5\n}\n\n"            // lines 10 to 14
	flowTable(t, [][3]string{
		{"the contract is known", itf + right + "func f() {\n\tvar i I = T(0)\n\tr := i.m()\n\tassert r >= 1\n}\n", "undecided|proved"},
		{"in an expression", itf + right + "func f() {\n\tvar i I = T(0)\n\tr := i.m() + i.m()\n\tassert r >= 2\n}\n", "undecided|proved"},
		{"the implementation is not", itf + right + "func f() {\n\tvar i I = T(0)\n\tr := i.m()\n\tassert r == 5\n}\n", "undecided|f.gobra:18" + assertion},
		{"an implementation that breaks the contract", itf + "ensures r == 0\nfunc (t T) m() (r int) {\n\treturn 0\n}\n\nfunc f() {\n\tvar i I = T(0)\n\tr := i.m()\n\tassert r >= 1\n}\n", "!proved"},
		{"an implementation that breaks its own", itf + "ensures r == 5\nfunc (t T) m() (r int) {\n\treturn 0\n}\n\nfunc f() {\n\tvar i I = T(0)\n\tr := i.m()\n}\n", "!proved"},
		{"a receiver that may be nil", itf + "func f(i I) {\n\tr := i.m()\n}\n", "undecided|f.gobra:11 precondition_error:receiver_is_nil_error"},
		{"deferred", itf + right + "func f() {\n\tvar i I = T(0)\n\tdefer i.m()\n}\n", "undecided"},
	})
}

// TestFlowContractOnly: of an imported function that nothing calls, the program has
// the contract only, and says so. A function that is used is checked whole.
func TestFlowContractOnly(t *testing.T) {
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "q"), 0o755); err != nil {
		t.Fatal(err)
	}
	const wrong = "ensures r == 1\nfunc Unused() (r int) {\n\treturn 2\n}\n"
	if err := os.WriteFile(filepath.Join(dir, "q", "q.gobra"), []byte("package q\n\nensures r == 1\nfunc Used() (r int) {\n\treturn inner()\n}\n\nensures r == 1\nfunc inner() (r int) {\n\treturn 1\n}\n\ndecreases\npure func Pure() (r int) {\n\treturn 1\n}\n\n"+wrong), 0o644); err != nil {
		t.Fatal(err)
	}
	src := []byte("package main\n\nimport \"q\"\n\npreserves true\nfunc f() {\n\ta := q.Used()\n\tassert a == 1\n}\n")
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: "main.gobra", Src: src}}, front.PackageOptions{Include: []string{dir}})
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]bool{}
	for _, f := range p.Functions {
		got[f.Name] = f.ContractOnly
	}
	want := map[string]bool{"main.f": false, "q.Used": false, "q.inner": false, "q.Pure": false, "q.Unused": true}
	if !maps.Equal(got, want) || len(p.Outside) != 0 {
		t.Errorf("got %v, outside %+v; want %v", got, p.Outside, want)
	}
}

// TestFlowDeferShared has deferred calls that change a shared result. A return assigns
// its operands, then the deferred calls run, then the result is read from memory
// (Desugar.scala:624-645 and 711-722, ControlEncoding.scala:25-39). "undecided" is for
// a tree without share.
func TestFlowDeferShared(t *testing.T) {
	const (
		ensures = " postcondition_error:assertion_error"
		access  = " assignment_error:permission_error"
	)
	const add = "requires acc(x)\nensures acc(x) && *x == old(*x) + n\nfunc add(x *int, n int) {\n\t*x = *x + n\n}\n\n" // six lines
	const set = "requires acc(x)\nensures acc(x) && *x == n\nfunc set(x *int, n int) {\n\t*x = n\n}\n\n"                // six lines
	const take = "requires acc(p)\nfunc take(p *int) {\n}\n\n"                                                          // four lines
	const nop = "func nop() {\n}\n\n"                                                                                   // three lines
	flowTable(t, [][3]string{
		{"the operand comes before the call", add + "ensures r == 6\nfunc f() (r int) {\n\tshare r\n\tdefer add(&r, 1)\n\treturn 5\n}\n", "undecided|proved"},
		{"the operand is not the result", add + "ensures r == 5\nfunc f() (r int) {\n\tshare r\n\tdefer add(&r, 1)\n\treturn 5\n}\n", "undecided|f.gobra:9" + ensures},
		{"no operand", add + "ensures r == 1\nfunc f() (r int) {\n\tshare r\n\tdefer add(&r, 1)\n}\n", "undecided|proved"},
		{"the last call comes first", add + set + "ensures r == 8\nfunc f() (r int) {\n\tshare r\n\tdefer add(&r, 1)\n\tdefer set(&r, 7)\n\treturn 5\n}\n", "undecided|proved"},
		{"one of two results is shared", add + "ensures r == 6 && b\nfunc f() (r int, b bool) {\n\tshare r\n\tdefer add(&r, 1)\n\treturn 5, true\n}\n", "undecided|proved"},
		{"a return and the end of the body", add + "ensures b ==> r == 6\nensures !b ==> r == 1\nfunc f(b bool) (r int) {\n\tshare r\n\tdefer add(&r, 1)\n\tif b {\n\t\treturn 5\n\t}\n}\n", "undecided|proved"},
		{"the return may not write", take + nop + "func f() (r int) {\n\tshare r\n\tdefer nop()\n\ttake(&r)\n\treturn 5\n}\n", "undecided|f.gobra:14" + access},
		{"the call takes the result away", take + "func f() (r int) {\n\tshare r\n\tdefer take(&r)\n\treturn 5\n}\n", "undecided|f.gobra:7" + access},
		// The write of a return is inside the loop, so the loop has to hold the result.
		{"a return in a loop that does not hold the result", nop + "func f(b bool) (r int) {\n\tshare r\n\tdefer nop()\n\tfor b {\n\t\treturn 5\n\t}\n}\n", "undecided|f.gobra:10" + access},
		{"the same without a deferred call", "func f(b bool) (r int) {\n\tshare r\n\tfor b {\n\t\treturn 5\n\t}\n}\n", "undecided|f.gobra:6" + access},
		{"a return in a loop that holds the result", nop + "ensures b ==> r == 5\nfunc f(b bool) (r int) {\n\tshare r\n\tdefer nop()\n\tinvariant acc(&r)\n\tfor b {\n\t\treturn 5\n\t}\n}\n", "undecided|proved"},
	})
}

// flowAnswer compares an answer with what is wanted. "undecided|X" is for a file for
// which X is Gobra's answer and which one of our two paths refuses, or that waits
// for a lane that is not merged. "!X" is every answer but X.
func flowAnswer(got, want string) bool {
	if not, ok := strings.CutPrefix(want, "!"); ok {
		return got != not
	}
	return slices.Contains(strings.Split(want, "|"), got)
}

// flowTable decides files with a name, a source from line 3 on, and an answer.
func flowTable(t *testing.T, cases [][3]string) {
	t.Helper()
	for _, c := range cases {
		t.Run(c[0], func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "f.gobra")
			if err := os.WriteFile(path, []byte("package main\n\n"+c[1]), 0o644); err != nil {
				t.Fatal(err)
			}
			if got, reason := decideFlow(t, path, nil); !flowAnswer(got, c[2]) {
				t.Errorf("got %s (%s), want %s", got, reason, c[2])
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
		{"type error in a body only", map[string]string{"main.gobra": "import \"p\"\n", "p/p.gobra": "func g() {\n\tx = 1\n}\n"}, "undecided|proved"},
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
			if got, reason := decideFlow(t, filepath.Join(dir, "main.gobra"), []string{"."}); !flowAnswer(got, c.want) {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}

// TestFlowPackages has packages for the shared path: every main.gobra has a
// preserves, which the package lane refuses. The expectations follow from
// docs/parity-lanes/flow/SEMANTICS.md and PACKAGES.md; Gobra was not run.
//
// A file has its whole text, so the lines are its own.
func TestFlowPackages(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		requires  = " precondition_error:assertion_error"
	)
	next := func(clause, name, value string) string { // promises x + 1 for x > 0
		return "package " + clause + "\n\nrequires x > 0\nensures r == x + 1\nfunc " + name + "(x int) (r int) {\n\treturn " + value + "\n}\n"
	}
	client := func(imports, body string) string { // the first line of body is line 7
		return "package main\n\nimport " + imports + "\n\npreserves true\nfunc f() {\n" + body + "}\n"
	}
	call := client("\"q\"", "\ta := q.Next(1)\n\tassert a == 2\n")
	for _, c := range []struct {
		name  string
		files map[string]string
		want  string
	}{
		{"a function", map[string]string{"main.gobra": call, "q/q.gobra": next("q", "Next", "x + 1")}, "proved"},
		{"only its contract is known", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Any(1)\n\tassert a == 2\n"), "q/q.gobra": "package q\n\nfunc Any(x int) (r int) {\n\treturn x + 1\n}\n"}, "main.gobra:8" + assertion},
		{"a wrong function", map[string]string{"main.gobra": call, "q/q.gobra": next("q", "Next", "x")}, "undecided"},
		{"a wrong function that is not called", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n"), "q/q.gobra": next("q", "Next", "x")}, "proved"},
		{"a wrong function behind a right one", map[string]string{"main.gobra": call,
			"q/q.gobra": "package q\n\nimport \"p\"\n\nrequires x > 0\nensures r == x + 1\nfunc Next(x int) (r int) {\n\tr = p.Next(x)\n}\n", "p/p.gobra": next("p", "Next", "x")}, "undecided"},
		{"requires, of a wrong function too", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Next(0)\n"), "q/q.gobra": next("q", "Next", "x")}, "main.gobra:7" + requires},
		{"a contract that has no value, not called", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n"), "q/q.gobra": "package q\n\nrequires 1 / x == 1\nfunc g(x int) {\n}\n"}, "undecided"},

		// Gobra has no rule about capital letters.
		{"a private name", map[string]string{"main.gobra": client("\"q\"", "\ta := q.next(1)\n\tassert a == 2\n"), "q/q.gobra": next("q", "next", "x + 1")}, "proved"},
		{"a name that is not there", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Last(1)\n"), "q/q.gobra": next("q", "Next", "x + 1")}, "main.gobra:7 type_error"},
		{"a name without its qualifier", map[string]string{"main.gobra": client("\"q\"", "\ta := Next(1)\n"), "q/q.gobra": next("q", "Next", "x + 1")}, "main.gobra:7 type_error"},
		{"a name of the importing package", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n") + "\nconst k = 1\n", "q/q.gobra": "package q\n\nensures r == k\nfunc g() (r int) {\n\treturn 1\n}\n"}, "main.gobra:3 type_error"},

		// A name means the member of the package that the text is in.
		{"one constant name, that of the callee", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Get()\n\tassert a == 1\n") + "\nconst k = 2\n", "q/q.gobra": "package q\n\nconst k = 1\n\nensures r == k\nfunc Get() (r int) {\n\treturn k\n}\n"}, "proved"},
		{"one constant name, that of the caller", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Get()\n\tassert a == k\n") + "\nconst k = 2\n", "q/q.gobra": "package q\n\nconst k = 1\n\nensures r == k\nfunc Get() (r int) {\n\treturn k\n}\n"}, "main.gobra:8" + assertion},
		{"a pure function uses names of its package", map[string]string{"main.gobra": client("\"q\"", "\tassert q.Get() == 1\n\tassert q.Get() == k\n") + "\nconst k = 2\n", "q/q.gobra": "package q\n\nconst k = 1\n\ndecreases\npure func Get() (r int) {\n\treturn k\n}\n"}, "main.gobra:8" + assertion},
		{"a wrong pure function that is not called", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n"), "q/q.gobra": "package q\n\nensures r == 2\ndecreases\npure func Get() (r int) {\n\treturn 1\n}\n"}, "undecided"},
		{"one type name", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n") + "\ntype T int\n", "q/q.gobra": "package q\n\ntype T bool\n"}, "undecided"},

		// An import whose package clause is that of the importing file.
		{"the same clause, other names", map[string]string{"main.gobra": client("m \"q\"", "\ta := m.Next(1)\n\tassert a == 2\n"), "q/q.gobra": next("main", "Next", "x + 1")}, "proved"},
		{"the same clause, no qualifier", map[string]string{"main.gobra": client("\"q\"", "\ta := main.Next(1)\n\tassert a == 2\n"), "q/q.gobra": next("main", "Next", "x + 1")}, "proved"},
		{"the same clause, one name in both", map[string]string{"main.gobra": client("m \"q\"", "\ta := m.f(1)\n\tassert a == 2\n"), "q/q.gobra": next("main", "f", "x + 1")}, "undecided"},

		{"a syntax error in the import", map[string]string{"main.gobra": client("\"q\"", "\tassert true\n"), "q/q.gobra": "package q\n\nfunc (\n"}, "main.gobra:3 type_error"},
		{"a type error in a contract, used", map[string]string{"main.gobra": client("\"q\"", "\tq.g()\n"), "q/q.gobra": "package q\n\nensures nope\nfunc g() {\n}\n"}, "main.gobra:3 type_error"},
		{"an outline in the import", map[string]string{"main.gobra": client("\"q\"", "\ta := q.Out()\n\tassert a == 2\n"), "q/q.gobra": "package q\n\nensures r == 2\nfunc Out() (r int) {\n\tensures r == 2\n\toutline (\n\t\tr = 1\n\t)\n}\n"}, "undecided"},
		{"unqualified", map[string]string{"main.gobra": client(". \"q\"", "\ta := Next(1)\n\tassert a == 2\n"), "q/q.gobra": next("q", "Next", "x + 1")}, "proved"},
		{"unqualified, the package's own name wins", map[string]string{"main.gobra": client(". \"q\"", "\ta := Next(1)\n\tassert a == 5\n") + "\nensures r == 5\nfunc Next(x int) (r int) {\n\treturn 5\n}\n", "q/q.gobra": next("q", "Next", "x + 1")}, "proved"},
		{"a package with two files", map[string]string{"main.gobra": call, "q/a.gobra": next("q", "Next", "x + one"), "q/b.gobra": "package q\n\nconst one = 1\n"}, "proved"},
		{"a loop in each of two files", map[string]string{"main.gobra": client("\"q\"", "\ta := q.A()\n\tb := q.B()\n\tassert a >= 1 && b >= 2\n"),
			"q/a.gobra": "package q\n\nensures r >= 1\nfunc A() (r int) {\n\tr = 1\n\tinvariant r >= 1\n\tfor i := 0; i < 3; i++ {\n\t\tr += 1\n\t}\n}\n",
			"q/b.gobra": "package q\n\nensures r >= 2\nfunc B() (r int) {\n\tr = 2\n\tinvariant r >= 2\n\tfor i := 0; i < 3; i++ {\n\t\tr += 1\n\t}\n}\n"}, "proved"},

		// Options count in the verified file only.
		{"an include directory in the file", map[string]string{"main.gobra": "// ##(-I ./)\n" + call, "q/q.gobra": next("q", "Next", "x + 1")}, "proved"},
		{"an option that is not modelled", map[string]string{"main.gobra": "// ##(--overflow)\n" + call, "q/q.gobra": next("q", "Next", "x + 1")}, "undecided"},
		{"an option in an imported file", map[string]string{"main.gobra": call, "q/q.gobra": "// ##(--overflow)\n" + next("q", "Next", "x + 1")}, "proved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, src := range c.files {
				path := filepath.Join(dir, name)
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if got, reason := decideFlow(t, filepath.Join(dir, "main.gobra"), []string{"."}); !flowAnswer(got, c.want) {
				t.Errorf("got %s (%s), want %s", got, reason, c.want)
			}
		})
	}
}
