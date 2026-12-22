package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawMathematicalArraySymbolicReadControls(t *testing.T) {
	for _, tc := range []struct{ name, signature, pre, body, post, verdict, reason, witness string }{
		{"guarded literal", "i int", "0 <= i && i < 2", "n := ([2]int{6,6})[i]; return n", "r == 6", "proved", "verification", ""},
		{"selected second cell", "i int", "i == 1", "return ([2]int{6,9})[i]", "r == 9", "proved", "verification", ""},
		{"wrong selected value", "i int", "i == 1", "return ([2]int{6,9})[i]", "r == 6", "counterexample", "postcondition", "1"},
		{"lower bound obligation", "i int", "i == -1", "n := ([2]int{6,9})[i]; return n", "true", "counterexample", "negative index", "-1"},
		{"upper bound obligation", "i int", "i >= 2", "n := ([2]int{6,9})[i]; return n", "true", "counterexample", "index exceeds length", "2"},
		{"read-only array parameter", "a [2]int, i int", "0 <= i && i < 2", "return a[i]", "true", "proved", "verification", ""},
		{"guarded by the real array length", "a [2]int, i int", "0 <= i && i < len(a)", "return a[i]", "len(a) == 2", "proved", "verification", ""},
		{"parameter selected cell remains arbitrary", "a [2]int, i int", "i == 1", "return a[i]", "r == 0", "counterexample", "postcondition", "1"},
		{"scalar assignment of a selected cell", "i int", "0 <= i && i < 2", "r = ([2]int{6,6})[i]; return", "r == 6", "proved", "verification", ""},
		{"scalar copies beside a selected cell", "i int", "0 <= i && i < 2", "n := ([2]int{6,6})[i]; m := n; return m", "r == 6", "proved", "verification", ""},
		{"short-circuit RHS stays guarded", "a [2]int, i int", "i >= 2", "r = 0; if i < 2 && a[i] > 1 { r = 1 }; return", "r == 0", "proved", "verification", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package inventory\nrequires " + tc.pre + "\nensures " + tc.post + "\nfunc Read(" + tc.signature + ") (r int) { " + tc.body + " }\n"
			p, err := front.LoadGobraFile("array.gobra", []byte(src))
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Read")
			if r.Status != tc.verdict || !strings.Contains(r.Reason, tc.reason) {
				t.Fatalf("want %s %q: %+v", tc.verdict, tc.reason, r)
			}
			if tc.witness != "" {
				found := false
				for _, v := range r.AbstractModel {
					found = found || (v.Name == "i" && v.Value == tc.witness)
				}
				if len(r.Parameters) != 0 || r.AbstractModelKind != "mathematical" || !found {
					t.Fatalf("need exact index witness, not Go arguments: %+v", r)
				}
			}
		})
	}
}

func TestRawMathematicalArrayFailsClosedBeyondReadOnlyScope(t *testing.T) {
	for _, body := range []string{
		"a[i] = 5; return a[i]",
		"return a[:][i]",
		"return ([2]int{1: 9})[i]",
		"return ([128]int{1,2})[i]",
		"return ([2]int{1,2})[i] / i",
	} {
		p, err := front.LoadGobraFile("refused.gobra", []byte("package inventory\nfunc Read(a [2]int, i int) int { "+body+" }\n"))
		if p != nil || err == nil {
			t.Fatalf("unsupported heap/bounds form admitted: %s: %+v %v", body, p, err)
		}
	}
}
