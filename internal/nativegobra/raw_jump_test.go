package nativegobra_test

import (
	"errors"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestLoopJumps(t *testing.T) {
	const (
		fromLoop = "abstract-counterexample"
		entry    = "loop invariant is not established"
		kept     = "loop invariant is not preserved"
		measure  = "loop measure may not decrease"
		post     = "loop function postcondition"
	)
	for _, tc := range []struct{ name, src, status, reason string }{
		// What a loop forgets. The first was once proved: continue l runs i++.
		{"the post statement runs after a labelled continue", "func g() {\nl:\ninvariant 0 <= i\nfor i := 0; i < 3; i++ {\nassert i == 0\nfor true { continue l }\nbreak } }", fromLoop, "assertion"},
		{"a write before a break is forgotten", "func g() { x := 0\nfor i := 0; i < 3; i++ {\nassert x == 0\nif i == 1 { x = 5\nbreak } } }", fromLoop, "assertion"},
		{"a write after a jump is not", "func g() { x := 0\nfor i := 0; i < 3; i++ {\ncontinue\nx = 5 }\nassert x == 0 }", "proved", ""},
		{"nor one after a block that always jumps", "func g(b bool) { x := 0\nfor i := 0; i < 3; i++ {\nif b { continue } else { break }\nx = 5 }\nassert x == 0 }", "proved", ""},
		{"one after a loop that never ends still counts", "func g() { x := 0\nfor i := 0; i < 3; i++ {\nassert x == 0\nfor true { }\nx = 5 } }", fromLoop, "assertion"},
		{"an inner write is forgotten by the outer loop", "func g() { x := 0\nfor i := 0; i < 3; i++ {\nassert x == 0\nfor j := 0; j < 2; j++ { x = 1 } } }", fromLoop, "assertion"},
		{"a bool is forgotten too", "func g() { b := false\nfor i := 0; i < 3; i++ { b = true }\nassert !b }", fromLoop, "assertion"},

		// Where a jump goes, and with what.
		{"break does not make the condition false", "func g() {\ni := 0\ninvariant 0 <= i && i <= 3\nfor i < 3 { break }\nassert i == 3 }", fromLoop, "assertion"},
		{"a normal exit does", "func g() {\ni := 0\ninvariant 0 <= i && i <= 3\nfor i < 3 { i++ }\nassert i == 3 }", "proved", ""},
		{"break need not keep the invariant", "func g() { x := 0\ninvariant x == 0\nfor true { x = 7\nbreak }\nassert x == 7 }", "proved", ""},
		{"nor may one be assumed after it", "func g() { x := 0\ninvariant x == 0\nfor x < 1 { x = 7\nbreak }\nassert x == 0 }", fromLoop, "assertion"},
		{"continue must keep it", "func g() { x := 0\ninvariant x == 0\nfor i := 0; i < 3; i++ { x = 1\nif i == 1 { continue }\nx = 0 } }", fromLoop, kept},
		{"an outer continue keeps the outer one", "func g() { x := 0\nl:\ninvariant x == 0\nfor i := 0; i < 3; i++ {\ninvariant x == 0\nfor j := 0; j < 3; j++ { x = 1\ncontinue l } } }", fromLoop, kept},
		{"an outer break skips both", "func g() { x := 0\nl:\ninvariant x == 0\nfor true {\ninvariant x == 0\nfor true { x = 1\nbreak l } }\nassert x == 1 }", "proved", ""},
		{"an invariant false at the start", "func g() { x := 1\ninvariant x == 0\nfor x == 0 { x = 0 }\nassert false }", refuted, entry},
		{"an endless loop has no after", "func g() { x := 0\nfor true { x++ }\nassert false }", "proved", ""},

		// Measures.
		{"a measure that shrinks", "decreases\nfunc g(n int) {\ninvariant 0 <= i\ndecreases n - i\nfor i := 0; i < n; i++ { } }", "proved", ""},
		{"one that does not", "func g(n int) {\ndecreases n\nfor i := 0; i < n; i++ { } }", fromLoop, measure},
		{"one that is not bounded below", "func g() { x := 0\ndecreases x\nfor true { x-- } }", fromLoop, measure},
		{"continue does not escape it", "func g(n int) { i := 0\ndecreases n - i\nfor i < n {\nif i == 5 { continue }\ni++ } }", fromLoop, measure},
		{"break does", "func g(n int) { i := 0\ndecreases n - i\nfor i < n {\nif i == 5 { break }\ni++ } }", "proved", ""},
		{"no measure claims nothing about the end", "func g(n int) { for true { continue } }", "proved", ""},

		// Without a loop.
		{"unbounded integers do not overflow", "ensures r == x + 1\nfunc g(x int) (r int) { return x + 1 }", "proved", ""},
		{"a wrong sum", "ensures r == x + 1\nfunc g(x int) (r int) { return x - 1 }", refuted, post},
		{"one branch is wrong", "ensures r >= 0\nfunc g(x int) (r int) { if x < 0 { r = -x } else { r = x - 1 } }", refuted, post},
		{"both are right", "ensures r >= 0 && (r == x || r == -x)\nfunc g(x int) (r int) { if x < 0 { r = -x } else { r = x } }", "proved", ""},
		{"a parameter that is not used", "ensures r\nfunc g(x int) (r bool) { return true }", "proved", ""},
		{"contradictory requires without a loop", "requires x < 0 && x > 0\nensures r == 7\nfunc g(x int) (r int) { return x }", undecided, ""},
		{"nothing is assumed about a call", "ensures r == 2\nfunc g(x int) (r int) { return h(x) }\nensures false\nfunc h(x int) (r int) { return 1 }", "refused", ""},

		// Arithmetic and contracts.
		{"division truncates", "func g() (r int) { x := -3\ninvariant x == -3 || x == -1\nfor x == -3 { x = x / 2 }\nassert x == -1 }", "proved", ""},
		{"the remainder has the sign of the left", "func g(n int) {\ninvariant true\nfor i := 0; i < 2; i++ { assert n < 0 || n % 3 >= 0\nassert n >= 0 || n % -3 <= 0 } }", "proved", ""},
		{"it is not always positive", "func g(n int) { for i := 0; i < 2; i++ { assert n % 2 != -1 } }", fromLoop, "assertion"},
		{"integers are not reals", "func g(n int) { for i := 0; i < 2; i++ { assert 2 * n != 1 } }", "proved", ""},
		{"ensures names the argument, not its copy", "ensures r == n\nfunc g(n int) (r int) {\nfor i := 0; i < 2; i++ { }\nn = 0\nr = 0 }", fromLoop, post},
		{"a result left unset is zero", "ensures r == 0 && !b\nfunc g() (r int, b bool) {\nfor i := 0; i < 2; i++ { } }", "proved", ""},
		{"return operands are read first", "ensures r == 2 && q == 1\nfunc g() (r int, q int) {\nfor i := 0; i < 2; i++ { }\nr = 1\nq = 2\nreturn q, r }", "proved", ""},
		{"contradictory requires prove nothing", "requires n < 0 && n > 0\nensures false\nfunc g(n int) { for i := 0; i < n; i++ { } }", undecided, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.status == "refused" {
				if p, err := front.LoadGobraFile("p.gobra", []byte("package p\n"+tc.src+"\n")); err == nil {
					t.Fatalf("admitted: %+v", p)
				}
				return
			}
			got := proveArraySource(t, "package p\n"+tc.src+"\n")["g"]
			if got.Status != tc.status || tc.reason != "" && got.Reason != tc.reason {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

func TestLoopJumpTypeErrors(t *testing.T) {
	for _, tc := range []struct {
		src   string
		lines []int
	}{
		{"func g() {\nbreak\ncontinue }", []int{3, 4}},
		{"func g() {\nfor true {\nbreak m }\nfor true {\ncontinue m } }", []int{4, 6}},
		{"func g() {\nl:\nfor true { break l }\nfor true {\nbreak l } }", []int{6}}, // l encloses only the first loop
		{"func g() {\nfor true { break\ncontinue m } }", []int{4}},                  // also where nothing runs
	} {
		p, err := front.LoadGobraFile("p.gobra", []byte("package p\n"+tc.src+"\n"))
		var typed *front.RawTypeErrors
		if p != nil || !errors.As(err, &typed) {
			t.Errorf("%q: want type errors, got %+v %v", tc.src, p, err)
			continue
		}
		var lines []int
		for _, d := range typed.Diagnostics() {
			lines = append(lines, d.Position.Line)
		}
		if len(lines) != len(tc.lines) {
			t.Errorf("%q: want lines %v, got %v", tc.src, tc.lines, lines)
			continue
		}
		for i := range lines {
			if lines[i] != tc.lines[i] {
				t.Errorf("%q: want lines %v, got %v", tc.src, tc.lines, lines)
			}
		}
	}
}

func TestLoopJumpRefusals(t *testing.T) {
	const in = "for i := 0; i < 3; i++ { "
	for _, src := range []string{
		"decreases\nfunc g(n int) { " + in + "} }",                     // a loop without the measure it needs
		"decreases\nfunc g(n int) { for true { break\n" + in + "} } }", // also where nothing runs
		"decreases n\nfunc g(n int) { " + in + "} }",
		"func g(n int) {\ndecreases\n" + in + "} }",
		"func g(n int) {\ndecreases n, 3\n" + in + "} }",
		"func g(n int) {\ndecreases n\ndecreases n\n" + in + "} }",
		"func g(n int) (r int) { " + in + "return 1 } }",
		"func g(n int) { " + in + "g(n) } }",
		"func g(n int) { " + in + "n = n * n } }",
		"func g(n int) { " + in + "n = 3 / n } }",
		"func g(n int) { " + in + "n = n / 0 } }",
		"func g(n int) { " + in + "n *= 2 } }",
		"func g(n int) { " + in + "n := 2 } }",
		"func g(n int) { " + in + "n, i = i, n } }",
		"func g(n int8) { " + in + "n++ } }",
		"func g(n int) { " + in + "assert n } }",
		"func g(n int) { " + in + "assert n == true } }",
		"func g(n int) { " + in + "assert (n == 1 ==> n == 1) } }",
		"func g(n int) { " + in + "assert old(n) == n } }",
		"func g(n int) {\ninvariant n == m\n" + in + "m := 1 } }",
		"func g(n int) {\ninvariant n == n\nn = 1\n" + in + "} }",
		"requires r == 0\nfunc g() (r int) { " + in + "} }",
		"func g(n int) {\nl:\n" + in + "} }", // Go rejects an unused label
		"func g(n int) { " + in + "goto l }\nl:\nn = 1 }",
		"func g(n int) { " + in + "assume false } }",
	} {
		p, err := front.LoadGobraFile("p.gobra", []byte("package p\n"+src+"\n"))
		var typed *front.RawTypeErrors
		if p != nil || err == nil || errors.As(err, &typed) {
			t.Errorf("want a refusal for %q, got %+v %v", src, p, err)
		}
	}
	src := []byte("package p\nfunc g() { for i := 0; i < 3; i++ { continue } }\n")
	if p, err := front.LoadGobraSnapshot("p.gobra", src, front.RawOptions{Overflow: true}); err == nil {
		for _, f := range p.Functions {
			if f.Loops != nil {
				t.Errorf("checked arithmetic must not use unbounded integers: %+v", f)
			}
		}
	}
}
