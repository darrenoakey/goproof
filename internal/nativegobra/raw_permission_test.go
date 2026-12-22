package nativegobra_test

import (
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const permissionCell = "package p\ntype cell struct { val int }\nconst one = 1\nconst zero = 0\nconst yes = true\n"

func TestRecordPermissionAccounting(t *testing.T) {
	const (
		noRead  = "assertion: record field read requires positive permission"
		noWrite = "record field write requires full permission"
		noGive  = "record call requires sufficient permission"
		noKeep  = "record postcondition acc exceeds owned permission"
		half    = "requires acc(&x.val, 1/2)\nensures acc(&x.val, 1/2)\nfunc f(x *cell) { }\n"
		take    = "requires acc(&x.val, 1/2)\nfunc f(x *cell) { }\n"
		some    = "requires acc(&x.val, _)\nensures acc(&x.val, _)\nfunc f(x *cell) { }\n"
		two     = "requires acc(&x.val, 1/2) && acc(&y.val, 1/2)\nfunc f(x *cell, y *cell) { }\n"
	)
	for _, tc := range []struct{ name, src, status, reason string }{
		// framing
		{"a kept half keeps the value", half + "func g() { x := &cell{4}\nf(x)\nassert x.val == 4 }", "proved", ""},
		{"giving the only half away and back loses the value", half + "requires acc(&x.val, 1/2) && x.val == 4\nfunc g(x *cell) { f(x)\nassert x.val == 4 }", refuted, "assertion"},
		{"a kept quarter keeps the value", "requires acc(&x.val, 1/4)\nfunc f(x *cell) { }\nrequires acc(&x.val, 1/2) && x.val == 4\nfunc g(x *cell) { f(x)\nassert x.val == 4 }", "proved", ""},
		{"a returned half can be recombined for a write", half + "func g() { x := &cell{4}\nf(x)\nx.val = 5\nassert x.val == 5 }", "proved", ""},
		{"another cell is untouched", take + "func g() { x := &cell{4}\ny := &cell{5}\nf(x)\nf(x)\nassert y.val == 5 }", "proved", ""},
		// exhaustion
		{"two halves are gone", take + "func g() { x := &cell{4}\nf(x)\nf(x)\nassert x.val == 4 }", refuted, noRead},
		{"a third half cannot be given", take + "func g() { x := &cell{4}\nf(x)\nf(x)\nf(x) }", refuted, noGive},
		{"half does not allow a write", take + "func g() { x := &cell{4}\nf(x)\nx.val = 5 }", refuted, noWrite},
		{"ensures cannot return the same half twice", "requires acc(&x.val, 1/2)\nensures acc(&x.val, 1/2) && acc(&x.val, 1/2)\nfunc g(x *cell) { }", refuted, noKeep},
		{"ensures cannot return more than was held", "requires acc(&x.val, one/2)\nensures acc(&x.val, one/one)\nfunc g(x *cell) { }", refuted, noKeep},
		// aliases
		{"an alias spends the same permission", take + "func g() { x := &cell{4}\ny := x\nf(x)\nf(y)\nassert x.val == 4 }", refuted, noRead},
		{"two halves of one cell through aliases", two + "func g() { x := &cell{4}\ny := x\nf(x, y)\nassert y.val == 4 }", refuted, noRead},
		{"halves of distinct cells leave halves", two + "func g() { x := &cell{4}\ny := &cell{5}\nf(x, y)\nassert x.val == 4 && y.val == 5 }", "proved", ""},
		{"full permissions prove two pointers distinct", "requires acc(&x.val) && acc(&y.val)\nfunc g(x *cell, y *cell) { assert x != y }", "proved", ""},
		{"halves do not", "requires acc(&x.val, 1/2) && acc(&y.val, 1/2)\nfunc g(x *cell, y *cell) { assert x != y }", refuted, "assertion"},
		{"a write through one pointer may change the other", "requires acc(&x.val) && acc(&z.val) && x.val == 4\nfunc g(x *cell, z *cell) { y := x\ny.val = 5\nassert x.val == 4 }", refuted, "assertion"},
		// wildcards
		{"a wildcard call keeps the value", some + "func g() { x := &cell{4}\nf(x)\nf(x)\nassert x.val == 4 }", "proved", ""},
		{"a wildcard call ends write permission", some + "func g() { x := &cell{4}\nf(x)\nx.val = 5 }", refuted, noWrite},
		{"a wildcard never pays a fraction", "requires acc(&x.val, 1/9)\nfunc f(x *cell) { }\nrequires acc(&x.val, _)\nfunc g(x *cell) { f(x) }", refuted, noGive},
		{"a wildcard given first leaves no known half", "requires acc(&x.val, _) && acc(&x.val, 1/2)\nfunc f(x *cell) { }\nfunc g() { x := &cell{4}\nf(x) }", refuted, noGive},
		{"half plus a wildcard is not full", "requires acc(&x.val, 1/2) && acc(&x.val, _)\nfunc g(x *cell) { x.val = 5 }", refuted, noWrite},
		{"nothing cannot give a wildcard", "requires acc(&x.val, _)\nfunc f(x *cell) { }\nrequires acc(&y.val)\nfunc g(y *cell) { x := &cell{4}\nx = nil\nf(x) }", refuted, "record call requires nonnull cells and feasible aliased permissions"},
		{"full plus a wildcard also proves distinctness", "requires acc(&x.val) && acc(&y.val, _)\nfunc g(x *cell, y *cell) { assert x != y }", "proved", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, permissionCell+tc.src+"\n")["g"]
			if got.Status != tc.status || (tc.reason != "" && got.Reason != tc.reason) {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

// A caller of a refuted function is never proved, however sound its own body.
func TestRecordCallerOfRefutedCalleeIsNotProved(t *testing.T) {
	out := proveArraySource(t, permissionCell+"requires acc(&x.val, _)\nensures acc(&x.val, _)\nfunc f(x *cell) { x.val = 0 }\nfunc g() { x := &cell{4}\nf(x)\nassert x.val == 4 }\n")
	if out["f"].Status != refuted || out["g"].Status != undecided || out["g"].BlockedBy != "f" {
		t.Fatalf("got %+v", out)
	}
}

func TestRecordPermissionTypeErrorsAndRefusals(t *testing.T) {
	load := func(src string) ([]int, error) {
		p, err := front.LoadGobraFile("p.gobra", []byte(permissionCell+src+"\n"))
		if err == nil {
			t.Fatalf("admitted %q: %+v", src, p)
		}
		var lines []int
		var rejected *front.RawTypeErrors
		if errors.As(err, &rejected) {
			for _, d := range rejected.Diagnostics() {
				lines = append(lines, d.Position.Line)
			}
		}
		return lines, err
	}
	for _, src := range []string{"true/2", "1/true", "yes/2", "1/yes", "(1+true)/2"} {
		if lines, err := load("requires acc(&x.val, " + src + ")\nfunc g(x *cell) { }"); len(lines) != 1 || lines[0] != 6 {
			t.Errorf("%s: want one type error on line 6, got %v: %v", src, lines, err)
		}
	}
	for _, src := range []string{
		"requires acc(&x.val, 0/2)\nfunc g(x *cell) { }",
		"requires acc(&x.val, 3/2)\nfunc g(x *cell) { }",
		"requires acc(&x.val, (0-1)/2)\nfunc g(x *cell) { }",
		"requires acc(&x.val, (1/2)/2)\nfunc g(x *cell) { }",
		"requires acc(&x.val, 1/4 + 1/4)\nfunc g(x *cell) { }",
		"requires acc(&x.val, one)\nfunc g(x *cell) { }",
		"requires acc(&x.val, one/2)\nfunc g(x *cell, one int) { }", // a parameter hides the constant
		"requires acc(&x.val, x.val/2)\nfunc g(x *cell) { }",
		"requires acc(&x.val, _, _)\nfunc g(x *cell) { }",
		"requires acc(_)\nfunc g(x *cell) { }",
		"requires acc(&x.val, 1/2) && x.val == _\nfunc g(x *cell) { }",
		"requires acc(&x.val) && acc(&x.val, 1/zero)\nfunc g(x *cell) { }", // reachability of the division is not modelled
		"requires acc(&x.val)\nensures acc(&x.val, 1/zero)\nfunc g(x *cell) { }",
		"requires acc(&x.val, 1/zero)\nfunc f(x *cell) { }\nfunc g() { x := &cell{1}\nf(x) }",
	} {
		if lines, err := load(src); len(lines) != 0 {
			t.Errorf("%q: want a refusal, not a type error: %v", src, err)
		}
	}
}

// One edit to an unchanged pinned file must change the outcome of the function
// it touches, at the exact line.
func TestPermissionFixtureMutants(t *testing.T) {
	for _, tc := range []struct {
		file, function, old, new, status string
		line                             int
	}{
		{"fields-simple1", "main", "requires acc(&x.val, 1/2) && x.val == 42\nensures acc(&x.val, 1/2)", "requires acc(&x.val, 1/1) && x.val == 42\nensures acc(&x.val, 1/2)", refuted, 14},
		{"fields-simple1", "main", "x := &cell{42};", "x := &cell{41};", refuted, 12},
		{"fields-simple3", "exprPerm", "const divisor = 1", "const divisor = 2", refuted, 17},
		{"fields-simple3", "exprPerm", "x.val == 0", "x.val == 42", refuted, 14},
		{"fields-fail1", "test", "func test(x *cell) {\n    assert x.val == 42\n    test2(x)", "func test(x *cell) {\n    assert x.val == 42\n", undecided, 33}, // now only its refuted callee blocks it,
		{"fields-wildcard-fail1", "main", "requires acc(&x.val, _)", "requires acc(&x.val)", refuted, 14},
	} {
		src, err := os.ReadFile("../../docs/parity-permissions/reference/" + tc.file + ".gobra")
		if err != nil {
			t.Fatal(err)
		}
		if strings.Count(string(src), tc.old) != 1 {
			t.Fatalf("%s: edit site %q is not unique", tc.file, tc.old)
		}
		got := proveArraySource(t, strings.Replace(string(src), tc.old, tc.new, 1))[tc.function]
		if got.Status != tc.status || got.Position.Line != tc.line {
			t.Errorf("%s: %q -> %q: want %s %s at line %d, got %+v", tc.file, tc.old, tc.new, tc.function, tc.status, tc.line, got)
		}
	}
}
