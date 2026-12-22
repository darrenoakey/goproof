package front_test

import (
	"context"
	"go/token"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const checkedLoopPrelude = "package inventory\n"

// checkedLoop lowers one raw checked function and proves it.
func checkedLoop(t *testing.T, code string) (front.Function, nativegobra.Outcome) {
	t.Helper()
	p, err := front.LoadGobraSnapshot("inventory.gobra", []byte(checkedLoopPrelude+code), front.RawOptions{Overflow: true, Int32: true})
	if err != nil {
		t.Fatalf("lower: %v", err)
	}
	f := p.Functions[0]
	return f, nativegobra.Prove(context.Background(), f)
}

// The pinned Gobra OverflowChecksTransform hoists the While condition's
// overflow check onto the pre-loop state and verifies the body for an
// arbitrary head under the condition in unbounded arithmetic. The pinned
// whileCheck therefore reports the body site 89:3, never the condition.
func TestRawCheckedLoopPinnedSiteIsTheBody(t *testing.T) {
	src, err := os.ReadFile("../../../docs/parity-fixtures/reference/overflow_int32.gobra")
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraSnapshot("reference/overflow_int32.gobra", src, front.RawOptions{Overflow: true, Int32: true})
	if err != nil {
		t.Fatalf("lower pinned file: %v", err)
	}
	var fn *front.Function
	for i := range p.Functions {
		if p.Functions[i].Name == "whileCheck" {
			fn = &p.Functions[i]
		}
	}
	if fn == nil {
		t.Fatal("whileCheck missing")
	}
	if !fn.HasCheckedLoopCut {
		t.Fatalf("whileCheck must be routed to the exact backend: cut=%v", fn.HasCheckedLoopCut)
	}
	// Goal inventory in source order: the hoisted condition check on the
	// pre-loop state (concrete, unstamped), then the body assignment.
	var sites []string
	var stamped []string
	for _, g := range fn.Goals {
		s := site(g.Position)
		sites = append(sites, s)
		if g.LoopHeadCut {
			stamped = append(stamped, s)
		}
	}
	if strings.Join(sites, ",") != "87:6,89:3" || strings.Join(stamped, ",") != "89:3" {
		t.Fatalf("want hoisted 87:6 then body 89:3 stamped, got sites=%v stamped=%v", sites, stamped)
	}
	r := nativegobra.Prove(context.Background(), *fn)
	if r.Status != "abstract-counterexample" || r.Position.Line != 89 || r.Position.Column != 3 || r.Reason != "integer overflow: add" {
		t.Fatalf("want pinned 89:3 loop-head refutation, got %+v", r)
	}
	if r.AbstractModelKind != nativegobra.CheckedLoopHeadKind || len(r.Parameters) != 0 || r.Callee != "" {
		t.Fatalf("want loop-head provenance with no source parameters: %+v", r)
	}
	if len(r.AbstractModel) != 1 || r.AbstractModel[0].Name != "x#1" || r.AbstractModel[0].Value != "2147483647" {
		t.Fatalf("want the replayed head MaxInt32, got %+v", r.AbstractModel)
	}
}

// Exact placement and honest provenance for the raw checked loop shapes.
func TestRawCheckedLoopObligationPlacement(t *testing.T) {
	for _, tc := range []struct {
		name, code, status, reason, kind string
		line, col                        int
		abstract                         []string // expected "name=value" pairs; else must be empty
		// witnessProperty: the replayed head is any value that satisfies the
		// guard and overflows the body, so assert those properties instead of
		// one of many valid models.
		witnessProperty bool
	}{
		// The hoisted condition check is concrete: a pre-loop state that
		// really overflows the guard is a genuine Go counterexample at the
		// condition's own site, in source order before any body obligation.
		{"pre-loop guard overflow is concrete", "func f() {\n\tx := 2147483647\n\tfor x + 1 > 0 {\n\t\tx += 1\n\t}\n}", "counterexample", "integer overflow: add", "", 4, 6, nil, false},
		// The body obligation under the mathematical guard is a replayed
		// Gobra loop-head obligation, never a Go execution.
		{"body obligation is a loop-head refutation", "func f() {\n\tx := 0\n\tfor x + 1 > 0 {\n\t\tx += 1\n\t}\n}", "abstract-counterexample", "integer overflow: add", nativegobra.CheckedLoopHeadKind, 5, 3, []string{"x#1=2147483647"}, false},
		// A guard on the body that bounds the assignment proves the loop
		// on the exact backend: this path verifies, it does not just refute.
		{"guarded body proves", "func f() {\n\tx := 0\n\tfor x + 1 > 0 {\n\t\tif x < 100 {\n\t\t\tx += 1\n\t\t}\n\t}\n}", "proved", "exact linear verification", "", 0, 0, nil, false},
		// An after-loop obligation shares the guard term on the exit path
		// but is not a body Assert. The loop body still refutes first here, in
		// source order; the after-loop goal must never be stamped.
		{"after-loop goal is not a loop-head refutation", "func f() (y int) {\n\tx := 0\n\tfor x + 1 > 0 {\n\t\tx += 1\n\t}\n\ty = x + 2147483647\n\ty += 1\n\treturn y\n}", "abstract-counterexample", "integer overflow: add", nativegobra.CheckedLoopHeadKind, 5, 3, []string{"x#1=2147483647"}, false},
		// Multiplication in the guard is exact arithmetic too. The replayed
		// head is whatever satisfies x*3 < 100; assert its properties, not
		// one of many valid models.
		{"product guard", "func f() {\n\tx := 0\n\tfor x * 3 < 100 {\n\t\tx += 2147483646\n\t}\n}", "abstract-counterexample", "integer overflow: add", nativegobra.CheckedLoopHeadKind, 5, 3, nil, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fn, r := checkedLoop(t, tc.code)
			if !fn.HasCheckedLoopCut {
				t.Fatalf("exact guard arithmetic must route to the exact backend")
			}
			if r.Status != tc.status || !strings.HasPrefix(r.Reason, tc.reason) || r.AbstractModelKind != tc.kind {
				t.Fatalf("want %s (%s) kind %q, got %+v", tc.status, tc.reason, tc.kind, r)
			}
			if (tc.line != 0 || tc.col != 0) && (r.Position.Line != tc.line || r.Position.Column != tc.col) {
				t.Fatalf("want site %d:%d, got %d:%d", tc.line, tc.col, r.Position.Line, r.Position.Column)
			}
			if len(r.Parameters) != 0 {
				t.Fatalf("a loop-head or local program has no source parameters: %+v", r.Parameters)
			}
			var got []string
			for _, p := range r.AbstractModel {
				got = append(got, p.Name+"="+p.Value)
			}
			if tc.witnessProperty {
				// The head is a named loop value that satisfies the exact
				// guard x*3 < 100 and overflows the body assignment.
				if len(got) != 1 || !strings.HasPrefix(got[0], "x#1=") {
					t.Fatalf("want one named loop-head value, got %v", got)
				}
				v, err := strconv.ParseInt(strings.TrimPrefix(got[0], "x#1="), 10, 64)
				if err != nil || v*3 >= 100 || v+2147483646 <= 2147483647 {
					t.Fatalf("replayed head %d must satisfy x*3<100 and overflow x+2147483646: %v", v, got)
				}
				return
			}
			if tc.abstract == nil && len(got) != 0 {
				t.Fatalf("want no abstract model, got %v", got)
			}
			if strings.Join(got, ",") != strings.Join(tc.abstract, ",") {
				t.Fatalf("want abstract model %v, got %v", tc.abstract, got)
			}
		})
	}
}

// A condition without runtime arithmetic reads identically in mathematical
// and wrapped arithmetic. It stays on the finite backend with the generic
// cut, exactly as before this change: an unbounded body obligation remains
// an abstract non-proof, and a genuinely bounded one still proves.
func TestRawCheckedLoopPlainGuardKeepsGenericCut(t *testing.T) {
	for _, tc := range []struct {
		code, status string
	}{
		{"func f(x int) {\n\tfor x > 0 {\n\t\tx += 1\n\t}\n}", "unknown"},
		{"func f(x int) {\n\tfor x > 0 && x < 10 {\n\t\tx += 1\n\t}\n}", "proved"},
		{"func f(x int) {\n\tfor x > 0 + 1 {\n\t\tx += 1\n\t}\n}", "unknown"},
	} {
		fn, r := checkedLoop(t, tc.code)
		if fn.HasCheckedLoopCut {
			t.Fatalf("plain guard must not be routed to the exact backend")
		}
		for _, g := range fn.Goals {
			if g.LoopHeadCut {
				t.Fatalf("plain guard goals must not carry loop-head provenance: %+v", g)
			}
		}
		if r.Status != tc.status {
			t.Fatalf("want %s, got %+v", tc.status, r)
		}
		if tc.status == "unknown" && !strings.Contains(r.Reason, "not proved from the loop invariants") {
			t.Fatalf("want generic abstract non-proof, got %+v", r)
		}
	}
}

// Division, remainder and conversions have no mathematical loop-head model
// here: the loop is refused at the condition, never proved.
func TestRawCheckedLoopUnsupportedHeadFailsClosed(t *testing.T) {
	for _, cond := range []string{"x / 2 > 0", "x % 2 > 0", "int64(x) + 1 > 0", "int8(x) > 0"} {
		code := "func f(x int) {\n\tfor " + cond + " {\n\t\tx += 1\n\t}\n}"
		_, err := front.LoadGobraSnapshot("inventory.gobra", []byte(checkedLoopPrelude+code), front.RawOptions{Overflow: true, Int32: true})
		if err == nil {
			t.Fatalf("%s: want refusal, lowered", cond)
		}
		if strings.Contains(err.Error(), "unexpected") || strings.Contains(err.Error(), "panic") {
			t.Fatalf("not a clean refusal: %v", err)
		}
	}
}

func site(p token.Position) string { return strconv.Itoa(p.Line) + ":" + strconv.Itoa(p.Column) }
