package nativegobra

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func lowerCalls(t *testing.T, sources ...string) *front.Program {
	t.Helper()
	files := make(map[string][]byte, len(sources))
	for i, src := range sources {
		files[string(rune('a'+i))+".go"] = []byte("package p\n" + src)
	}
	p, err := front.LoadFilesForArch(files, "amd64")
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func TestModularSelectionProvesDefinitions(t *testing.T) {
	const caller = `// @ ensures r == n
func Root(n uint8) (r uint8) { return Middle(n) }
// @ ensures r == n
func Middle(n uint8) (r uint8) { v := Leaf(n); return v }
// @ ensures r
func Unselected() (r bool) { return false }
`
	leaf := func(body string) string {
		return "// @ ensures r == old(x)\nfunc Leaf(x uint8) (r uint8) { " + body + " }"
	}
	ctx := context.Background()
	p := lowerCalls(t, caller, leaf("return x"))
	v := NewProver(p.Functions)
	if out := v.Prove(ctx, "Root"); out.Status != "proved" {
		t.Fatalf("valid cross-file chain: %+v", out)
	}
	if out := v.Prove(ctx, "Unselected"); out.Status != "counterexample" {
		t.Fatalf("unrelated function should be excluded only from Root's selection: %+v", out)
	}
	if out := Prove(ctx, p.Functions[0]); out.Status != "unknown" {
		t.Fatalf("stand-alone proof trusted absent definitions: %+v", out)
	}
	if out := NewProver(p.Functions[:2]).Prove(ctx, "Root"); out.Status != "unknown" || !strings.Contains(out.Reason, "missing proof definition: Leaf") {
		t.Fatalf("missing definitions did not block proof: %+v", out)
	}
	p = lowerCalls(t, caller, leaf("return 0"))
	out := NewProver(p.Functions).Prove(ctx, "Root")
	if out.Status != "unknown" || out.BlockedBy != "Middle" || !strings.Contains(out.Reason, "dependency Leaf not proved (counterexample): postcondition") || out.Position.Filename != "b.go" {
		t.Fatalf("false callee body contract did not block selected proof: %+v", out)
	}
}

func TestModularCallScopesAndRequires(t *testing.T) {
	const definitions = `// @ requires x
// @ ensures r && old(x)
func NeedTrue(x bool) (r bool) { x = false; return !x }
`
	for _, tc := range []struct {
		name, body, status, reason, callee string
		line                               int
	}{
		{"guarded", "if x { r = NeedTrue(x); return }; return true", "proved", "", "", 3},
		{"guarded initializer", "if x { if v := NeedTrue(x); v { return v }; return false }; return true", "proved", "", "", 3},
		{"unmet requires", "return NeedTrue(x)", "counterexample", "callee precondition: NeedTrue", "NeedTrue", 3},
		{"branch local", "if x { return NeedTrue(x) }; return x", "counterexample", "postcondition", "", 2},
		{"assert requires", "if !x { return true };\n// @ assert x\nreturn NeedTrue(x)", "proved", "", "", 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := lowerCalls(t, "// @ ensures r\nfunc Root(x bool) (r bool) { "+tc.body+" }", definitions)
			out := NewProver(p.Functions).Prove(context.Background(), "Root")
			if out.Status != tc.status || out.Callee != tc.callee || out.Position.Line != tc.line || (tc.reason != "" && out.Reason != tc.reason) {
				t.Fatalf("bad verdict: %+v", out)
			}
			if tc.status == "counterexample" && (len(out.Parameters) != 1 || out.Parameters[0] != (Parameter{"x", "false"}) || len(out.AbstractModel) != 0) {
				t.Fatalf("bad concrete model: %+v", out)
			}
		})
	}
}

func TestModularCallAbstractModels(t *testing.T) {
	const summaries = `// @ ensures true
func Weak(x bool) (r bool) { return x }
// @ requires x
// @ ensures r
func Strong(x bool) (r bool) { return x }
`
	for _, tc := range []struct {
		name, goal, body, callee string
		want                     []string
	}{
		{"fresh results, no inlining", "x", "a := Weak(true); b := Weak(true); return a == b", "", []string{"$call1:Weak", "$call2:Weak"}},
		{"abstract precondition", "x", "a := Weak(true); return Strong(a)", "Strong", []string{"$call1:Weak"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := lowerCalls(t, "// @ ensures "+tc.goal+"\nfunc Root() (x bool) { "+tc.body+" }", summaries)
			out := NewProver(p.Functions).Prove(context.Background(), "Root")
			if out.Status != "unknown" || out.Callee != tc.callee || out.AbstractModelKind != "call" || len(out.Parameters) != 0 || !strings.Contains(out.Reason, "not a concrete counterexample") || len(out.AbstractModel) != len(tc.want) {
				t.Fatalf("bad abstract diagnostic: %+v", out)
			}
			for i, name := range tc.want {
				if got := out.AbstractModel[i]; got.Name != name {
					t.Fatalf("model variables not fresh and ordered: %+v", out)
				}
			}
			if len(tc.want) == 2 && out.AbstractModel[0].Value == out.AbstractModel[1].Value {
				t.Fatalf("witness does not falsify result equality: %+v", out)
			}
		})
	}
}

func TestModularExactContractCannotBeAssumedWrapped(t *testing.T) {
	const callee = `// @ requires x == 127
// @ ensures x+1 > x && r == x
func Edge(x int8) (r int8) { return x }
`
	for _, tc := range []struct{ post, status string }{{"r == 127", "proved"}, {"r != 127", "unknown"}} {
		p := lowerCalls(t, "// @ ensures "+tc.post+"\nfunc Root() (r int8) { return Edge(127) }", callee)
		out := NewProver(p.Functions).Prove(context.Background(), "Root")
		if out.Status != tc.status || (tc.status == "unknown" && (out.AbstractModelKind != "call" || len(out.AbstractModel) != 1 || out.AbstractModel[0] != (Parameter{"$call1:Edge", "127"}))) {
			t.Fatalf("unsound finite call summary or invalid exact model for %s: %+v", tc.post, out)
		}
	}
	// The precondition itself must also use mathematical arithmetic at the
	// call site, and can produce a concrete counterexample independently of
	// an abstract return value.
	p := lowerCalls(t, "// @ ensures r == x\nfunc Root(x int8) (r int8) { return Edge(x) }", `// @ requires x+1 > 127
// @ ensures r == x
func Edge(x int8) (r int8) { return x }
`)
	out := NewProver(p.Functions).Prove(context.Background(), "Root")
	if out.Status != "counterexample" || out.Callee != "Edge" || len(out.Parameters) != 1 || out.Parameters[0].Name != "x" || out.Parameters[0].Value == "127" || len(out.AbstractModel) != 0 {
		t.Fatalf("unmet exact call precondition didn't produce a concrete model: %+v", out)
	}
}

func TestInconsistentCalleeIsNotAProof(t *testing.T) {
	p := lowerCalls(t, `// @ ensures r
func Root() (r bool) { if false { return Never() }; return true }
// @ requires false
// @ ensures false
func Never() (r bool) { return true }
`)
	out := NewProver(p.Functions).Prove(context.Background(), "Root")
	if out.Status != "unknown" || out.BlockedBy != "Never" || !strings.Contains(out.Reason, "requires clauses have no satisfying input") {
		t.Fatalf("inconsistent dependency was ignored: %+v", out)
	}
}
