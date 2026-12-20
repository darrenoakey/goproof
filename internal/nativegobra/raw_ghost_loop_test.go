package nativegobra_test

import (
	"context"
	"os"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func proveGhostLoop(t *testing.T, src, fn string) nativegobra.Outcome {
	t.Helper()
	p, err := front.LoadGobraSnapshot("loop.gobra", []byte(src), front.RawOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range p.Functions {
		if !f.Mathematical || f.Heap != nil {
			t.Fatalf("%s: expected scalar mathematical lowering", f.Name)
		}
	}
	return nativegobra.NewProver(p.Functions).Prove(context.Background(), fn)
}

// The unchanged pinned fixture is proved by real induction goals, not by an
// empty or skipped verification condition set.
func TestRawGhostLoopPinnedFixtureProvedByInduction(t *testing.T) {
	src, err := os.ReadFile("../../docs/parity-fixtures/reference/loops-ghost-simple1.gobra")
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraSnapshot("reference/loops-ghost-simple1.gobra", src, front.RawOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != 1 || !p.Functions[0].Mathematical {
		t.Fatalf("functions: %+v", p.Functions)
	}
	reasons := map[string]int{}
	for _, g := range p.Functions[0].Goals {
		if g.Position.Line != 8 {
			t.Fatalf("goal outside the invariant line: %+v", g)
		}
		reasons[g.Reason]++
	}
	if reasons["loop invariant establishment"] != 1 || reasons["loop invariant preservation"] != 1 || len(reasons) != 2 {
		t.Fatalf("goals: %v", reasons)
	}
	r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "foo")
	if r.Status != "proved" || !strings.Contains(r.Reason, "mathematical") || r.Position.Line != 6 {
		t.Fatalf("pinned fixture: %+v", r)
	}
}

func TestRawGhostLoopVerdicts(t *testing.T) {
	for _, c := range []struct {
		name, src, status, reason string
		line                      int
		model                     string
	}{
		{"ghost zero value establishes", "package p\nfunc f() {\n\tghost var n int\n\tinvariant n == 1\n\tfor i := 0; i < 64; i++ {}\n}\n",
			"counterexample", "loop invariant establishment", 4, ""},
		{"bounded counter is inductive", "package p\nfunc f() {\n\tghost var n bool = true\n\tinvariant n && 0 <= i && i <= 64\n\tfor i := 0; i < 64; i++ {}\n}\n",
			"proved", "mathematical", 2, ""},
		{"weak invariant is a cut, not a source bug", "package p\nfunc f() {\n\tinvariant i <= 3\n\tfor i := 0; i < 64; i++ {}\n}\n",
			"unknown", "loop invariant preservation: not proved from the loop invariants", 3, ""},
		// Machine int64 would wrap at x = MaxInt64; Gobra's default Int does not.
		{"unchecked int is mathematical", "package p\nfunc f(x int) {\n\ty := x + 1\n\tinvariant x < y\n\tfor k := 0; k < 1; k++ {}\n}\n",
			"proved", "no Go overflow guarantee", 2, ""},
		{"ghost initializer reads executable input", "package p\nfunc f(x int) {\n\tghost var n int = x\n\tinvariant n >= 0\n\tfor k := 0; k < 3; k++ {}\n}\n",
			"counterexample", "loop invariant establishment", 4, "x=-"},
		{"executable updates stay frame-checked", "package p\nfunc f() {\n\ts := 0\n\tinvariant 0 <= s && s <= i\n\tfor i := 0; i < 64; i++ {\n\t\tif i > 10 {\n\t\t\ts += 1\n\t\t}\n\t}\n}\n",
			"proved", "mathematical", 2, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			r := proveGhostLoop(t, c.src, "f")
			if r.Status != c.status || !strings.Contains(r.Reason, c.reason) || r.Position.Line != c.line {
				t.Fatalf("want %s %q line %d: %+v", c.status, c.reason, c.line, r)
			}
			if c.model != "" {
				if r.AbstractModelKind != "mathematical" || len(r.AbstractModel) != 1 || !strings.HasPrefix(r.AbstractModel[0].Name+"="+r.AbstractModel[0].Value, c.model) {
					t.Fatalf("model: %+v", r)
				}
			}
		})
	}
}

func TestRawGhostLoopRefusesBeyondShape(t *testing.T) {
	loop := "package p\nfunc f() {\n\tghost var n int\n\tinvariant n == 0\n\tfor i := 0; i < 64; i++ {}\n}\n"
	for _, c := range []struct{ name, src, want string }{
		{"ghost read by guard", strings.Replace(loop, "i < 64", "i < n", 1), `ghost variable "n" used in executable code`},
		{"ghost written by executable code", strings.Replace(loop, "{}", "{ n = 1 }", 1), `ghost variable "n" used in executable code`},
		{"ghost flows into executable state", strings.Replace(loop, "{}", "{ x := n; x++ }", 1), `ghost variable "n" used in executable code`},
		{"ghost initializer reads ghost", strings.Replace(loop, "\tinvariant", "\tghost var m int = n\n\tinvariant m == 0 &&", 1), `ghost variable "n" used in executable code`},
		{"ghost statement form", strings.Replace(loop, "ghost var n int", "ghost n := 0", 1), "local `ghost var`"},
		{"detached invariant", strings.Replace(loop, "\tfor", "\tn2 := 0\n\tn2++\n\tfor", 1), "directly precede a for"},
		{"invariant sharing a line", strings.Replace(loop, "invariant n == 0\n\t", "invariant n == 0; ", 1), "own line"},
		{"decreases after invariant", strings.Replace(loop, "\tfor", "\tdecreases 64 - i\n\tfor", 1), "directly precede a for"},
		{"decreases alone", strings.Replace(loop, "\tinvariant n == 0", "\tdecreases 64 - i", 1), `unsupported Gobra identifier "decreases"`},
		{"Go truncating division", strings.Replace(loop, "{}", "{ k := i / 2; k++ }", 1), "unsupported token"},
		{"call", "package p\nfunc g() {}\nfunc f() {\n\tghost var n int\n\tinvariant n == 0\n\tfor i := 0; i < 64; i++ { g() }\n}\n", "unsupported raw ghost loop"},
		{"contract", strings.Replace(loop, "func f", "requires true\nfunc f", 1), "contracts and assertions are unsupported"},
		{"arithmetic invariant", strings.Replace(loop, "n == 0", "n + 1 == 1", 1), "arithmetic, conversions and calls are not supported"},
		{"narrow machine type", strings.Replace(loop, "var n int", "var n int8", 1), "explicit int or bool type"},
		{"result", strings.Replace(loop, "f()", "f() (r int)", 1), "no results"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := front.LoadGobraSnapshot("loop.gobra", []byte(c.src), front.RawOptions{})
			if err == nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("want %q, got %v", c.want, err)
			}
		})
	}
	_, err := front.LoadGobraSnapshot("loop.gobra", []byte(loop), front.RawOptions{Overflow: true})
	if err == nil || !strings.Contains(err.Error(), "default unchecked integers") {
		t.Fatalf("checked mode: %v", err)
	}
}
