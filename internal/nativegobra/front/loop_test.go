package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func loadLoop(t *testing.T, source string) (*front.Program, error) {
	t.Helper()
	return front.LoadFilesForArch(map[string][]byte{"loop.go": []byte("package loop\n" + source)}, "amd64")
}

// Each case is proved or refuted by invariant induction with the native
// solver over all inputs; nothing is unrolled or executed.
func TestLoopInvariantInductionWithNativeProver(t *testing.T) {
	for _, tc := range []struct {
		name, source, status, reason string
		line                         int
		abstract                     bool
	}{
		{"count to arbitrary n", `
// @ requires n >= 0
// @ ensures r == n
func F(n int) (r int) {
	// @ invariant 0 <= i && i <= n && r == i
	// @ decreases n - i
	for i := 0; i < n; i++ {
		r++
	}
	return
}`, "proved", "verification condition(s)", 0, false},
		{"condition-only countdown", `
// @ requires x >= 0
// @ ensures r == 0
func F(x int32) (r int32) {
	// @ invariant x >= 0
	// @ decreases x
	for x > 0 {
		x--
	}
	return x
}`, "proved", "verification condition(s)", 0, false},
		{"frame and pre-loop path", `
// @ ensures r >= k && r >= 0
func F(n int, k int) (r int) {
	m := k
	if m < 0 {
		m = 0
	}
	// @ invariant 0 - 1 < i
	for i := 0; i < n; i++ {
		// @ assert m >= 0 && m >= k
	}
	return m
}`, "proved", "verification condition(s)", 0, false},
		{"nested loops", `
// @ ensures a > 0 && b > 0 ==> r
func F(a, b uint8) (r bool) {
	// @ invariant i <= a && (i > 0 && b > 0 ==> r)
	// @ decreases a - i
	for i := uint8(0); i < a; i++ {
		// @ invariant j <= b && (j > 0 ==> r)
		// @ decreases b - j
		for j := uint8(0); j < b; j++ {
			r = true
		}
	}
	return
}`, "proved", "verification condition(s)", 0, false},
		{"return inside body", `
// @ ensures r >= 0
func F(n int) (r int) {
	// @ invariant i >= 0
	for i := 0; i < n; i++ {
		if i == 5 {
			return i
		}
	}
	return 0
}`, "proved", "verification condition(s)", 0, false},
		{"loop without condition", `
// @ requires n >= 0
// @ ensures r == n
func F(n int) (r int) {
	// @ invariant 0 <= r && r <= n
	// @ decreases n - r
	for {
		if r == n {
			return
		}
		r++
	}
}`, "proved", "verification condition(s)", 0, false},
		{"not established", `
// @ ensures r == 0
func F(n int) (r int) {
	// @ invariant i == 1
	for i := 0; i < n; i++ {
	}
	return
}`, "counterexample", "loop invariant establishment", 5, false},
		{"unsatisfiable invariant is not vacuous", `
// @ ensures false
func F(n int) (r int) {
	// @ invariant false
	for i := 0; i < n; i++ {
	}
	return
}`, "counterexample", "loop invariant establishment", 5, false},
		{"not preserved", `
// @ ensures r == 0
func F(n int) (r int) {
	// @ invariant r == 0
	for i := 0; i < n; i++ {
		r++
	}
	return
}`, "unknown", "loop invariant preservation", 5, true},
		{"modified variable is havocked", `
// @ ensures r == 0
func F(n int) (r int) {
	// @ invariant 0 <= i
	for i := 0; i < n; i++ {
		r = 1
	}
	return
}`, "unknown", "postcondition", 3, true},
		{"exact path keeps abstract goals unknown", `
// @ ensures r == 0 && n + n == 2 * n
func F(n int) (r int) {
	// @ invariant 0 <= i
	for i := 0; i < n; i++ {
		r = 1
	}
	return
}`, "unknown", "postcondition", 3, true},
		{"exact path counterexample has no loop-head values", `
// @ ensures true
func F(n int) (r int) {
	// @ assert n + n == 2 * n
	// @ invariant i == 1
	for i := 0; i < n; i++ {
	}
	return
}`, "counterexample", "loop invariant establishment", 6, false},
		{"exit needs negated condition", `
// @ requires n >= 0 && n < 100
// @ ensures r == n + 1
func F(n int) (r int) {
	// @ invariant 0 <= r && r <= n
	for r < n {
		r++
	}
	return
}`, "unknown", "postcondition", 4, true},
		{"overflow in body from head state", `
// @ ensures true
func F(n int) (r int) {
	// @ invariant 0 <= i
	for i := 0; i < n; i++ {
		r += 2
	}
	return
}`, "unknown", "integer overflow: add", 7, true},
		{"measure does not decrease", `
// @ requires n >= 0
// @ ensures r == n
func F(n int) (r int) {
	// @ invariant 0 <= r && r <= n
	// @ decreases r
	for r < n {
		r++
	}
	return
}`, "unknown", "loop termination measure", 7, true},
		{"measure unbounded", `
// @ requires n <= 0
// @ ensures true
func F(n int) (r int) {
	// @ invariant n <= 0
	// @ decreases n
	for n > -100 {
		n--
	}
	return
}`, "unknown", "loop termination measure", 7, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := loadLoop(t, tc.source)
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("expected one native function, got (%v, %v)", p, err)
			}
			f := p.Functions[0]
			out := nativegobra.Prove(context.Background(), f)
			t.Logf("%s: %s: %s; goals=%d parameters=%v", out.Status, out.Position, out.Reason, len(f.Goals), out.Parameters)
			if out.Status != tc.status || !strings.Contains(out.Reason, tc.reason) || (tc.line != 0 && out.Position.Line != tc.line) {
				t.Fatalf("want %s at loop.go:%d: %s", tc.status, tc.line, tc.reason)
			}
			if tc.status == "proved" {
				return
			}
			for _, param := range out.Parameters {
				if strings.Contains(param.Name, "#") {
					t.Fatalf("reported loop-head value %v as a source parameter", param)
				}
			}
			// A falsified goal over the havocked loop head is never
			// reported as a source counterexample.
			if (tc.status == "unknown") != tc.abstract {
				t.Fatalf("status %s for Abstract=%v goal", tc.status, tc.abstract)
			}
			found := false
			for _, g := range f.Goals {
				if g.Position == out.Position && strings.HasPrefix(out.Reason, g.Reason) && g.Abstract == tc.abstract {
					found = true
				}
			}
			if !found {
				t.Fatalf("no goal with Abstract=%v matches the outcome", tc.abstract)
			}
		})
	}
}

// The invariant is assumed only on the loop path, over fresh head inputs.
func TestLoopHeadIsFreshAndPathScoped(t *testing.T) {
	p, err := loadLoop(t, `
// @ requires n >= 0 && n <= 100
// @ ensures r == n
func F(n int) (r int) {
	k := 3
	// @ invariant 0 <= i && i <= n && r == i
	for i := 0; i < n; i++ {
		r++
	}
	// @ assert k == 3
	return r + k - k
}`)
	if err != nil {
		t.Fatal(err)
	}
	f := p.Functions[0]
	var names []string
	for _, in := range f.Inputs {
		names = append(names, in.Name)
	}
	if strings.Join(names, ",") != "n,r#1,i#2" || len(f.Assumptions) != 1 {
		t.Fatalf("inputs %v, %d assumptions", names, len(f.Assumptions))
	}
	counts := map[string]int{}
	for _, g := range f.Goals {
		counts[g.Reason]++
		if g.Abstract != (g.Reason != "loop invariant establishment") {
			t.Errorf("%s: Abstract = %v", g.Reason, g.Abstract)
		}
	}
	if counts["loop invariant establishment"] != 1 || counts["loop invariant preservation"] != 1 || counts["postcondition"] != 1 || counts["assertion"] != 1 {
		t.Fatalf("goals: %v", counts)
	}
	if out := nativegobra.Prove(context.Background(), f); out.Status != "proved" {
		t.Fatalf("%+v", out)
	}
}

func TestUnsupportedLoopsFailClosed(t *testing.T) {
	const post = "// @ ensures true\nfunc F(n int) (r int) {\n"
	for _, tc := range []struct{ name, source, reason string }{
		{"break", post + "for i := 0; i < n; i++ {\nbreak\n}\nreturn\n}", "unsupported statement *ast.BranchStmt"},
		{"continue", post + "for i := 0; i < n; i++ {\ncontinue\n}\nreturn\n}", "unsupported statement *ast.BranchStmt"},
		{"label", post + "L:\nfor i := 0; i < n; i++ {\ncontinue L\n}\nreturn\n}", "unsupported statement *ast.LabeledStmt"},
		{"range", post + "for i := range n {\nr = i\n}\nreturn\n}", "unsupported statement *ast.RangeStmt"},
		{"blank line", post + "// @ invariant r == 0\n\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "not directly above"},
		{"not a loop", post + "// @ invariant r == 0\nr = 1\nreturn\n}", "not directly above"},
		{"comment between", post + "// @ invariant r == 0\n// note\n// @ invariant r == 0\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "not directly above"},
		{"same line", post + "// @ invariant r == 0\nfor r < 0 {}; for r > 5 {}\nreturn\n}", "single for statement"},
		{"trailing", post + "r = 0 // @ invariant r == 0\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "standalone line"},
		{"decreases first", post + "// @ decreases n - i\n// @ invariant i <= n\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "decreases must be the last"},
		{"two measures", post + "// @ decreases n - i\n// @ decreases n\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "decreases must be the last"},
		{"lexicographic", post + "// @ decreases n, i\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "unsupported contract character"},
		{"wildcard", post + "// @ decreases _\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "specification type"},
		{"empty measure", post + "// @ decreases\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "requires an expression"},
		{"boolean measure", post + "// @ decreases i < n\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "must be an integer"},
		{"old", post + "// @ invariant old(n) >= 0\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "old is only supported in postconditions"},
		{"body local", post + "// @ invariant j == 0\nfor i := 0; i < n; i++ {\nj := 0\nr = j\n}\nreturn\n}", "undefined: j"},
		{"invariant arithmetic", post + "// @ invariant r == 2 * i\nfor i := 0; i < n; i++ {\nr += 2\n}\nreturn\n}", "arithmetic, conversions and calls are not supported in loop invariants"},
		{"invariant negation", post + "// @ invariant -i <= 0\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "arithmetic, conversions and calls are not supported in loop invariants"},
		{"invariant conversion", post + "// @ invariant int8(i) >= 0\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "arithmetic, conversions and calls are not supported in loop invariants"},
		{"invariant widening", post + "// @ invariant int64(i) >= 0\nfor i := int32(0); i < 5; i++ {\n}\nreturn\n}", "arithmetic, conversions and calls are not supported in loop invariants"},
		{"heap", post + "// @ invariant acc(&r)\nfor i := 0; i < n; i++ {\n}\nreturn\n}", "specification type"},
		{"in contract", "// @ invariant true\n" + post + "return\n}", "not directly above"},
		{"reserved", post + "invariant := 0\nreturn invariant\n}", "reserved Gobra keyword"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := loadLoop(t, tc.source)
			if p != nil || err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("got (%v, %v), want refusal mentioning %q", p, err, tc.reason)
			}
		})
	}
}
