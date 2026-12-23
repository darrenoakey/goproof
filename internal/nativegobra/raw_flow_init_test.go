package nativegobra_test

import (
	"errors"
	"os"
	"path/filepath"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The expectations of this file follow from docs/parity-lanes/flow/PACKAGES.md,
// Initialization and package invariants. Gobra was not run on the programs.

// TestFlowMain: func main of a package main runs right after the initialization, so what
// it requires has to follow from that (Desugar.scala:3758).
func TestFlowMain(t *testing.T) {
	const wrong = " main_pre_error:assertion_error"
	flowTable(t, [][3]string{
		{"nothing required", "ensures true\nfunc main() {\n}\n", "proved"},
		{"false", "requires false\nfunc main() {\n}\n", "f.gobra:3" + wrong},
		{"false, and a wrong body is not noticed", "requires false\nfunc main() {\n\tassert false\n}\n", "f.gobra:3" + wrong},
		// This one can hold, so main itself is proved, and only this obligation fails.
		{"what nobody establishes", "decreases\npure func p() (b bool)\n\nrequires p()\nfunc main() {\n}\n", "f.gobra:6" + wrong},
		{"true", "requires 1 < 2\nfunc main() {\n}\n", "proved"},
		{"preserves", "preserves false\nfunc main() {\n}\n", "f.gobra:3" + wrong},
		{"the second clause", "requires true\nrequires 1 > 2\nfunc main() {\n}\n", "f.gobra:4" + wrong},
		{"by a function", "ensures b == (n > 0)\ndecreases\npure func up(n int) (b bool) {\n\treturn n > 0\n}\n\nrequires up(1)\nrequires up(0)\nfunc main() {\n}\n", "f.gobra:10" + wrong},
		{"the expression is on the next line", "requires true &&\n\t1 > 2\nfunc main() {\n}\n", "f.gobra:3" + wrong},
		{"permission to a global variable", "var g@ int\n\nrequires acc(&g)\nfunc main() {\n}\n", "undecided"},
		{"what init would establish", "func init() {\n}\n\nrequires true\nfunc main() {\n}\n", "undecided"},
		{"a method main", "type T int\n\nrequires n > 0\nfunc (t T) main(n int) {\n}\n", "undecided|proved"},
		{"another function", "requires n > 0\nfunc f(n int) {\n}\n\nensures true\nfunc main() {\n}\n", "proved"},
	})
}

// TestFlowMainImported: Gobra asks this of the package under verification only
// (Desugar.scala:412).
func TestFlowMainImported(t *testing.T) {
	const q = "package main\n\ndecreases\npure func P() (b bool)\n\nrequires P()\nfunc main() {\n}\n\nensures r == 1\nfunc One() (r int) {\n\treturn 1\n}\n"
	const user = "\n\nimport m \"q\"\n\nensures true\nfunc f() {\n\ta := m.One()\n\tassert a == 1\n}\n"
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "q"), 0o755); err != nil {
		t.Fatal(err)
	}
	for name, src := range map[string]string{"q/q.gobra": q, "p.gobra": "package p" + user} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if got, reason := decideFlow(t, filepath.Join(dir, "p.gobra"), []string{"."}); got != "proved" {
		t.Errorf("got %s (%s), want proved", got, reason)
	}
}

// TestFlowMainElsewhere: only a package main has such a function.
func TestFlowMainElsewhere(t *testing.T) {
	src := []byte("package p\n\nrequires false\nfunc main() {\n}\n")
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: "p.gobra", Src: src}}, front.PackageOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != 1 || len(p.Outside) != 0 {
		t.Errorf("got %d functions and %d outside, want one function", len(p.Functions), len(p.Outside))
	}
}

// TestFlowMainRaw: the lanes for one file have no such check, so they refuse.
func TestFlowMainRaw(t *testing.T) {
	for _, c := range []struct {
		name, src string
		refused   bool
	}{
		{"required", "package main\n\nrequires false\nfunc main() {}\n", true},
		{"preserved", "package main\n\npreserves false\nensures true\nfunc main() {}\n", true},
		{"required by another", "package main\n\nrequires b\nensures b\nfunc f(b bool) {}\n\nensures true\nfunc main() {}\n", false},
		{"required by a method", "package main\n\ntype T struct{}\n\nrequires b\nfunc (t T) m(b bool) {}\n\nensures true\nfunc main() {}\n", false},
		{"another package", "package p\n\nrequires false\nensures true\nfunc main() {}\n", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := front.LoadGobraFile("f.gobra", []byte(c.src))
			if got := errors.Is(err, front.ErrMainRequires); got != c.refused {
				t.Errorf("refused for main: %v (%v), want %v", got, err, c.refused)
			}
		})
	}
}
