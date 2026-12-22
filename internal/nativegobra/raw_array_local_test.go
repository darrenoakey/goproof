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
	} {
		if p, err := front.LoadGobraFile("array.gobra", []byte("package p\n"+src+"\n")); err == nil {
			t.Fatalf("admitted: %s: %+v", src, p)
		}
	}
}

type fixtureMutant struct {
	function, old, new, reason string
	line                       int
}

// checkFixtureMutants proves the unchanged pinned file, then requires each
// one-token falsification of it to be refuted at the exact line.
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
		if got.Status != "counterexample" || got.Reason != m.reason || got.Position.Line != m.line {
			t.Errorf("%q -> %q: want %s refuted at line %d, got %+v", m.old, m.new, m.function, m.line, got)
		}
	}
}

func TestArrayIndexSimple3AndItsMutants(t *testing.T) {
	checkFixtureMutants(t, "array-index-simple3.gobra", []fixtureMutant{
		{"test2", "assert a[3] == 12", "assert a[3] == 42", "assertion", 14},
		{"test3", "requires a == b", "requires true", "assertion", 20},
		{"test4", "var b [2]int", "var b [2]int = [2]int{0, 1}", "callee precondition: test3", 28},
		{"test4", "assert a[0] == 0", "assert a[0] == 12", "assertion", 29},
		{"test4", "assert b[0] == 0", "assert b[0] == 24", "assertion", 30},
		{"test4", "assert a[1] != b[1]", "assert a[1] == b[1]", "assertion", 32},
		{"test4", "assert a != b", "assert a == b", "assertion", 33},
	})
}
