package front_test

import (
	"context"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestScalarAssertionsAndOldWithNativeProver(t *testing.T) {
	for _, tc := range []struct {
		name, status, reason string
		line                 int
		parameter            nativegobra.Parameter
	}{
		{"assert-old-good", "proved", "verification condition(s)", 4, nativegobra.Parameter{}},
		{"assert-bad", "counterexample", "assertion", 7, nativegobra.Parameter{Name: "x", Value: "true"}},
		{"old-bad", "counterexample", "postcondition", 3, nativegobra.Parameter{}},
		{"old-unsupported", "unsupported", "old operand must be a scalar input parameter", 3, nativegobra.Parameter{}},
		{"assert-model-boundary", "unknown", "outside finite specification arithmetic: add", 6, nativegobra.Parameter{}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.Load(filepath.Join("testdata", tc.name))
			if tc.status == "unsupported" {
				if p != nil || err == nil || !strings.Contains(err.Error(), "snapshot.go:"+strconv.Itoa(tc.line)+":") || !strings.Contains(err.Error(), tc.reason) {
					t.Fatalf("got (%v, %v), want refusal at snapshot.go:%d: %s", p, err, tc.line, tc.reason)
				}
				t.Logf("unsupported: %v", err)
				return
			}
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("expected one native function, got (%v, %v)", p, err)
			}
			out := nativegobra.Prove(context.Background(), p.Functions[0])
			t.Logf("%s: %s: %s; parameters=%v", out.Status, out.Position, out.Reason, out.Parameters)
			if out.Status != tc.status || !strings.Contains(out.Reason, tc.reason) || out.Position.Filename != "snapshot.go" || out.Position.Line != tc.line {
				t.Fatalf("want %s at snapshot.go:%d: %s", tc.status, tc.line, tc.reason)
			}
			if tc.parameter.Name != "" && (len(out.Parameters) != 1 || out.Parameters[0] != tc.parameter) {
				t.Fatalf("counterexample should reach failing branch with input %v", tc.parameter)
			}
		})
	}
}

func TestUnsupportedScalarAnnotationPlacementAndScope(t *testing.T) {
	for _, tc := range []struct{ name, source, reason string }{
		{"embedded", "// @ ensures r\nfunc F(x bool) (r bool) {\nreturn (\n// @ assert false\nx)\n}", "not between statements"},
		{"trailing", "// @ ensures r\nfunc F(x bool) (r bool) {\nx = !x // @ assert false\nreturn x\n}", "standalone line"},
		{"outside", "// @ assert true\n// @ ensures r\nfunc F() (r bool) { return true }", "not between statements"},
		{"not-a-directive", "//  @ ensures r\nfunc F() (r bool) { return true }", "unsupported annotation marker"},
		{"embedded-cr", "// @ ensures r\nfunc F() (r bool) {\n// @ ass\rert false\nreturn true\n}", "unsupported whitespace in annotation"},
		{"non-lexer-space", "// @ ensures r\nfunc F() (r bool) {\n// @ assert\u00a0false\nreturn true\n}", "unsupported whitespace in annotation"},
		{"future-local", "// @ ensures r\nfunc F() (r bool) {\n// @ assert x\nx := true\nreturn x\n}", "undefined: x"},
		{"body-old", "// @ ensures r\nfunc F(x bool) (r bool) {\n// @ assert old(x)\nreturn x\n}", "old is only supported in postconditions"},
		{"requires-old", "// @ requires old(x)\n// @ ensures r\nfunc F(x bool) (r bool) { return x }", "old is only supported in postconditions"},
		{"result-old", "// @ ensures old(r)\nfunc F(x bool) (r bool) { return x }", "not an input parameter"},
		{"labeled-old", "// @ ensures r == old[init](x)\nfunc F(x bool) (r bool) { return x }", "unsupported contract character"},
		{"proof-block", "// @ ensures r\nfunc F() (r bool) {\n// @ assert true by {}\nreturn true\n}", "unsupported contract character"},
		{"keyword", "// @ ensures r\nfunc F(old bool) (r bool) { return old }", "reserved Gobra keyword"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadFiles(map[string][]byte{"snapshot.go": []byte("package snapshot\n" + tc.source)})
			if p != nil || err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("got (%v, %v), want refusal mentioning %q", p, err, tc.reason)
			}
			t.Logf("unsupported: %v", err)
		})
	}
}
