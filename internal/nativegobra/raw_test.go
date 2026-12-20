package nativegobra_test

import (
	"bytes"
	"context"
	"go/token"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawGobraSnapshotProvesOriginalSyntax(t *testing.T) {
	const name = "reference/scalars.gobra"
	const source = `package demo

requires x
ensures r == old(x)
func Save(x bool) (r bool) {
	saved := x
	x = !x
	if x { assert false } else { assert saved }
	return saved
}

ensures r == old(x)
func Negate(x bool) (r bool) { return !x }

func Fails(x bool) {
	if x { assert !x; }
}

requires x && !x
func Vacuous(x bool) { assert false }

ensures x ==> x
func ImplicitExit(x bool) { }
`
	// Use CRLF to exercise the original byte offsets, not rewritten lines.
	src := []byte(strings.ReplaceAll(source, "\n", "\r\n"))
	original := bytes.Clone(src)
	p, err := front.LoadGobraFile(name, src)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != 5 || len(p.Files) != 1 || p.Files[0] != name || !bytes.Equal(src, original) {
		t.Fatalf("changed snapshot or function inventory: %+v", p)
	}
	for i, want := range []struct {
		fn, status, reason string
		line, col          int
		site               string
	}{
		{"Save", "proved", "", 5, 1, "func Save"},
		{"Negate", "counterexample", "postcondition", 12, 1, "ensures r == old(x)\r\nfunc Negate"},
		{"Fails", "counterexample", "assertion", 16, 9, "assert !x"},
		{"Vacuous", "unknown", "requires clauses have no satisfying input", 20, 1, "func Vacuous"},
		{"ImplicitExit", "proved", "", 23, 1, "func ImplicitExit"},
	} {
		fn := p.Functions[i]
		got := nativegobra.Prove(context.Background(), fn)
		pos := token.Position{Filename: name, Offset: bytes.Index(original, []byte(want.site)), Line: want.line, Column: want.col}
		if fn.Name != want.fn || got.Status != want.status || got.Position != pos || (want.reason != "" && got.Reason != want.reason) {
			t.Errorf("%s: wanted %s (%s) at %+v, got %+v", want.fn, want.status, want.reason, pos, got)
		}
		if want.fn == "Fails" && (len(got.Parameters) != 1 || got.Parameters[0] != (nativegobra.Parameter{Name: "x", Value: "true"})) {
			t.Errorf("native counterexample was not replayed: %+v", got)
		}
	}
}

func TestRawGobraRefusesOutsideItsFragment(t *testing.T) {
	const name = "raw.gobra"
	for _, tc := range []struct{ name, body, reason string }{
		{"comment specification", "//@ ensures true\nfunc F() { }", "raw Gobra"},
		{"ignored Go directive", "//line evil.gobra:20\nfunc F() { assert true }", "raw.gobra:2:1"},
		{"unknown keyword", "func F() { assume true }", `unsupported Gobra identifier "assume"`},
		{"skip unsupported dead arm", "func F() { if false { assume true }; assert true }", `unsupported Gobra identifier "assume"`},
		{"bodyless function", "ensures true\nfunc F()", "body-bearing function"},
		{"no goals", "func F() {}", "no verification conditions"},
		{"implicit hidden contract", "func F() { requires true\nassert true }", "misplaced requires"},
		{"detached contract", "func F() { assert true }\nensures true", "immediately precede"},
		{"assert as expression", "func F(x bool) (r bool) { return assert x }", "unsupported raw literal"},
		{"old in assert", "func F(x bool) { assert old(x) }", "old"},
		{"old of output", "ensures old(r)\nfunc F(x bool) (r bool) { return x }", "not an input parameter"},
		{"old of expression", "ensures old(!x)\nfunc F(x bool) (r bool) { return !x }", "scalar input parameter"},
		{"conversion", "ensures bool(x)\nfunc F(x bool) { }", "calls and conversions"},
		{"non Boolean input", "func F(x int8) { assert true }", "unsupported raw Gobra scalar parameter or result type"},
		{"early partial result", "func F() { assert true }\nfunc G() { refute true }", `unsupported Gobra identifier "refute"`},
		{"multiple line clause", "func F() { assert true &&\ntrue }", "unsupported token in raw assert"},
		{"scope", "func F(x bool) { if x { a := !x; x = a }; assert a }", "undefined: a"},
		{"requires cannot see output", "requires r\nensures r\nfunc F() (r bool) { return true }", `unsupported identifier "r"`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadGobraFile(name, []byte("package demo\n"+tc.body+"\n"))
			if p != nil || err == nil || !strings.HasPrefix(err.Error(), name+":") || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("want refusal %q in %s, got program %+v and %v", tc.reason, name, p, err)
			}
		})
	}
}

func TestRawIntegerCheckingRequiresExplicitReferenceFlags(t *testing.T) {
	const code = `package timer
requires seconds <= 2147483647
ensures result > seconds
func Grow(seconds int) (result int) { return seconds+1 }
`
	for _, tc := range []struct {
		opts front.RawOptions
		want string
	}{{front.RawOptions{}, "unsupported"}, {front.RawOptions{Overflow: true, Int32: true}, "counterexample"}, {front.RawOptions{Overflow: true}, "proved"}} {
		p, err := front.LoadGobraSnapshot("timer.gobra", []byte(code), tc.opts)
		if tc.want == "unsupported" {
			if err == nil || p != nil {
				t.Fatal("unchecked default must not silently use checked semantics")
			}
			continue
		}
		if err != nil || len(p.Functions) != 1 {
			t.Fatalf("raw options %+v: %v", tc.opts, err)
		}
		r := nativegobra.Prove(context.Background(), p.Functions[0])
		if r.Status != tc.want {
			t.Fatalf("raw options %+v: %+v", tc.opts, r)
		}
	}
}
