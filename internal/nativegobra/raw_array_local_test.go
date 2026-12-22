package nativegobra_test

import (
	"context"
	"os"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func proveArraySource(t *testing.T, src string) map[string]nativegobra.Outcome {
	t.Helper()
	p, err := front.LoadGobraFile("array.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	prover := nativegobra.NewProver(p.Functions)
	out := make(map[string]nativegobra.Outcome)
	for _, f := range p.Functions {
		out[f.Name] = prover.Prove(context.Background(), f.Name)
	}
	return out
}

// Each caller g states something false for some input. Every one of these but
// the last four was once reported as proved.
func TestArrayLocalContractsStayModular(t *testing.T) {
	for _, tc := range []struct{ name, src, status, reason string }{
		{"another function's requires is not assumed", "requires a[0] == 1\nfunc f(a [2]int) { a[1] = 1 }\nfunc g(a [2]int) { a[1] = 2\nassert a[0] == 1 }", "counterexample", "assertion"},
		{"a callee's internal assertion is not a postcondition", "func f(a [2]int) { a[0] = 5\nassert a[0] == 5 }\nfunc g(a [2]int) { a[1] = 2\nf(a)\nassert a[0] == 5 }", "counterexample", "assertion"},
		{"ensures cannot discharge its own requires", "requires a[0] == 5\nensures a[0] == 5\nfunc f(a [2]int) { a[1] = 1 }\nfunc g(a [2]int) { a[1] = 2\nf(a) }", "counterexample", "callee precondition: f"},
		{"ensures reads the input, not the mutated copy", "ensures a[0] == 5\nfunc g(a [2]int) { a[0] = 5 }", "counterexample", "postcondition"},
		{"a refuted void callee blocks its caller", "ensures a[0] == 5\nfunc f(a [2]int) { a[0] = 5 }\nfunc g(a [2]int) { a[1] = 2\nf(a)\nassert a[0] == 5 }", "unknown", "dependency f not proved"},
		{"recursion is not self-justifying", "ensures false\nfunc g(a [2]int) { a[1] = 2\ng(a) }", "unknown", "recursive"},
		{"results of two calls are distinct", "ensures r[0] == a[0]\nfunc f(a [2]int) (r [2]int) { r[0] = a[0] }\nfunc g(a [2]int, b [2]int) { a[1] = 2\nf(a)\nf(b)\nassert a[0] == b[0] }", "unknown", "assertion"},
		{"return operands are read before results change", "ensures r == b && q == a\nfunc g(a [1]int, b [1]int) (r [1]int, q [1]int) { r = a\nq = b\nreturn q, r }", "proved", ""},
		{"swapped return is not sequential", "ensures r == b && q == b\nfunc g(a [1]int, b [1]int) (r [1]int, q [1]int) { r = a\nq = b\nreturn q, r }", "counterexample", "postcondition"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, "package p\n"+tc.src+"\n")["g"]
			if got.Status != tc.status || !strings.Contains(got.Reason, tc.reason) {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

func TestArrayLocalRefusesMalformedContracts(t *testing.T) {
	for _, src := range []string{
		"func g(a [2]int) { a[1] = 2 }\nrequires true",                         // belongs to no function
		"ensures x == 1\nfunc g(a [2]int) { a[1] = 2\nx := 1\nassert x == 1 }", // names a body local
		"requires r[0] == 0\nfunc g(a [2]int) (r [2]int) { r[0] = 0 }",         // names a result at entry
		"func g(a [2]int) { a[1] = 2\nassert a < 3 }",                          // array used as an integer
		"func g(a [2]int) { a[1] = 2\nassert a[0] }",                           // integer used as a Boolean
		"func g(a [2]int) { a[1] = 2\nif a[0] == 0 { assert a[1] == 3 } }",     // unsupported nesting is not skipped
		"func g() { var a [2][2]int\nassert a[1] == 0 }",
		"func g() { var a [2][2]int\nassert a[1][2] == 0 }",
		"func g() { var a [2][3]int\nvar b [2]int\nassert a[1] == b }",
	} {
		if p, err := front.LoadGobraFile("array.gobra", []byte("package p\n"+src+"\n")); err == nil {
			t.Fatalf("admitted: %s: %+v", src, p)
		}
	}
}

type fixtureMutant struct {
	function, old, new, status, reason string
	line                               int
}

const (
	refuted   = "counterexample"
	undecided = "unknown" // rests on an abstract call result

	abstractCall = "assertion; abstract call model, not a concrete counterexample"
)

// checkFixtureMutants proves the unchanged pinned file, then requires each
// one-token falsification of it to fail at the exact line.
func checkFixtureMutants(t *testing.T, name string, mutants []fixtureMutant) {
	t.Helper()
	src, err := os.ReadFile("../../docs/parity-arrays/reference/" + name)
	if err != nil {
		t.Fatal(err)
	}
	for fn, out := range proveArraySource(t, string(src)) {
		if out.Status != "proved" {
			t.Fatalf("unchanged %s: %s: %+v", name, fn, out)
		}
	}
	for _, m := range mutants {
		if strings.Count(string(src), m.old) != 1 {
			t.Fatalf("mutation site %q is not unique", m.old)
		}
		got := proveArraySource(t, strings.Replace(string(src), m.old, m.new, 1))[m.function]
		if got.Status != m.status || got.Reason != m.reason || got.Position.Line != m.line {
			t.Errorf("%q -> %q: want %s %s at line %d, got %+v", m.old, m.new, m.function, m.status, m.line, got)
		}
	}
}

func TestArrayIndexSimple3AndItsMutants(t *testing.T) {
	checkFixtureMutants(t, "array-index-simple3.gobra", []fixtureMutant{
		{"test2", "assert a[3] == 12", "assert a[3] == 42", refuted, "assertion", 14},
		{"test3", "requires a == b", "requires true", refuted, "assertion", 20},
		{"test4", "var b [2]int", "var b [2]int = [2]int{0, 1}", refuted, "callee precondition: test3", 28},
		{"test4", "assert a[0] == 0", "assert a[0] == 12", refuted, "assertion", 29},
		{"test4", "assert b[0] == 0", "assert b[0] == 24", refuted, "assertion", 30},
		{"test4", "assert a[1] != b[1]", "assert a[1] == b[1]", refuted, "assertion", 32},
		{"test4", "assert a != b", "assert a == b", refuted, "assertion", 33},
	})
}

func TestArrayIndexSimple4AndItsMutants(t *testing.T) {
	checkFixtureMutants(t, "array-index-simple4.gobra", []fixtureMutant{
		{"test1", "a[0] == 1 && a[1] == 2", "a[0] == 1 && a[1] == 3", refuted, "postcondition", 6},
		{"test2", "ensures a[0] == 1 && a[1] == 2", "ensures a[1] == 2", undecided, abstractCall, 14},
		{"test2", "assert a[1] == 2", "assert a[1] == 1", undecided, abstractCall, 15},
		{"test3", "r[0] = a", "r[0][1] = a[1]", refuted, "postcondition", 18},
		{"test4", "a[1] = 42", "a[0] = 42", undecided, abstractCall, 27},
		{"test4", "assert b[0][1] == 42", "assert b[0][2] == 42", undecided, abstractCall, 28},
	})
}

func TestArrayLocalNestedValues(t *testing.T) {
	for _, tc := range []struct{ name, body, status string }{
		{"store reaches one cell", "a[1][2] = 7\nassert a[1][2] == 7 && a[1][1] == 0 && a[0][2] == 0 && a[2][0] == 0", "proved"},
		{"store does not reach its neighbour", "a[1][2] = 7\nassert a[2][0] == 7", "counterexample"},
		{"row copy is independent", "b := a[1]\nb[0] = 3\nassert a[1][0] == 0 && b[0] == 3", "proved"},
		{"row copy is not an alias", "b := a[1]\nb[0] = 3\nassert a[1][0] == 3", "counterexample"},
		{"whole row store", "a[2] = [3]int{4, 5, 6}\nassert a[2][0] == 4 && a[2][2] == 6 && a[1][2] == 0 && len(a) == 4 && len(a[2]) == 3", "proved"},
		{"rows differ", "a[2] = [3]int{4, 5, 6}\nassert a[2] == a[1]", "counterexample"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, "package p\nfunc g() {\nvar a [4][3]int\n"+tc.body+"\n}\n")["g"]
			if got.Status != tc.status {
				t.Fatalf("want %s, got %+v", tc.status, got)
			}
		})
	}
}
