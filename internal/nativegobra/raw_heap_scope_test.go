package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawHeapShortScopePreservesDeferredCapture(t *testing.T) {
	const src = `package warehouse
requires acc(p) && *p == 5 && amount == 1
ensures acc(p) && *p == old(*p) + amount
func Add(p *int, amount int) { *p += amount }
requires acc(p)
ensures acc(p) && *p == 6
func Reset(p *int) {
    count := 1
    defer Add(p, count)
    count := 2
    {
        count := count + 3
        *p = count
    }
    count := 3
}
`
	for _, tc := range []struct{ input, want string }{
		{src, "proved"}, {strings.Replace(src, "&& *p == 6", "&& *p == 8", 1), "counterexample"},
	} {
		p, err := front.LoadGobraSnapshot("scope.gobra", []byte(tc.input), front.RawOptions{Overflow: true})
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Reset")
		if r.Status != tc.want || (tc.want == "counterexample" && (r.Reason != "heap postcondition" || r.Position.Line != 6 || r.Position.Column != 1)) {
			t.Fatalf("wrong captured/shadowed heap proof: %+v", r)
		}
	}
}

func TestRawHeapBranchLocalsUseCompilerBinding(t *testing.T) {
	const src = `package warehouse
requires acc(p)
ensures acc(p) && *p == 4
func Reset(p *int) {
    count := 4
    if *p == 0 {
        count := 10
        *p = count
    } else {
        count := 12
        *p = count
    }
    *p = count
}
`
	p, err := front.LoadGobraSnapshot("branch.gobra", []byte(src), front.RawOptions{Overflow: true})
	if err != nil {
		t.Fatal(err)
	}
	if r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Reset"); r.Status != "proved" {
		t.Fatalf("sibling shadows must not affect the outer binding: %+v", r)
	}
}

func TestRawHeapScopeStillRejectsInvalidDeclarations(t *testing.T) {
	for _, tc := range []struct{ body, want string }{
		{"n := 1; var n int = 2; *p = n", "n redeclared"},
		{"n := 1; n := true; *p = n", "cannot use true"},
		{"n, m := 1, 2; *p = n + m", "require one local"},
		{"n := 1; { p := n; n = p }; *p = n", "cannot bind or shadow a formal"},
	} {
		code := "package p\nrequires acc(p)\nensures acc(p)\nfunc Use(p *int) { " + tc.body + " }\n"
		p, err := front.LoadGobraSnapshot("refused.gobra", []byte(code), front.RawOptions{Overflow: true})
		if p != nil || err == nil || !strings.Contains(err.Error(), "refused.gobra:4:") || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("want %s at original line: %+v %v", tc.want, p, err)
		}
	}
	const ordinary = `package p
// @ requires acc(p)
// @ ensures acc(p)
func Use(p *int) {
    n := 1
    n := 2
    *p = n
}
`
	p, err := front.LoadFiles(map[string][]byte{"ordinary.go": []byte(ordinary)})
	if p != nil || err == nil || !strings.Contains(err.Error(), "ordinary.go:6:7: no new variables on left side of :=") {
		t.Fatalf("ordinary Go must retain its short-declaration error: %+v %v", p, err)
	}
}
