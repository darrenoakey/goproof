package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func checkHeapBranch(t *testing.T, program string) nativegobra.Outcome {
	t.Helper()
	p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte("package inventory\n" + program)})
	if err != nil {
		t.Fatal(err)
	}
	return nativegobra.NewProver(p.Functions).Prove(context.Background(), "Use")
}

const aliasContract = `// @ requires acc(p, 1/2) && acc(q, 1/2)
// @ ensures acc(p, 1/2) && acc(q, 1/2)
`

func TestAliasGuardAppliesToStateAndPermission(t *testing.T) {
	for _, tc := range []struct{ name, post, body, status, detail string }{
		{"only alias has a full share", "(p == q ? *p == 8 : *p == old(*p) && *q == old(*q))", "if p == q { *p = 8 }", "proved", "verification condition"},
		{"nonalias has only half", "true", "if p != q { *p = 8 }", "counterexample", "write requires full permission"},
		{"alias branch alone violates its postcondition", "(p == q ? *p == 9 : *q == old(*q))", "if p == q { *p = 8 }", "counterexample", "heap postcondition"},
		{"nested ternary remains guarded", "(p == q ? (old(*p) == 7 ? *q == 8 : *q == old(*q)) : *p == old(*p))", "if p == q && *p == 7 { *p = 8 }", "proved", "verification condition"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := aliasContract + "// @ ensures " + tc.post + "\nfunc Use(p,q *int64) { " + tc.body + " }\n"
			r := checkHeapBranch(t, src)
			if r.Status != tc.status || !strings.Contains(r.Reason, tc.detail) {
				t.Fatalf("want %s (%s): %+v", tc.status, tc.detail, r)
			}
			if tc.status != "counterexample" {
				return
			}
			actual := map[string]string{}
			for _, v := range r.AbstractModel {
				actual[v.Name] = v.Value
			}
			if r.AbstractModelKind != "heap" || actual["p"] == "" || actual["q"] == "" || (actual["p"] == actual["q"]) != strings.HasPrefix(tc.name, "alias branch") {
				t.Fatalf("counterexample should select the failing alias layout: %+v", r)
			}
		})
	}
}

func TestConditionalDeferredHeapMatchesSelectedExit(t *testing.T) {
	const leaf = `// @ requires acc(p) && *p == 5 && n == 1
// @ ensures acc(p) && *p == old(*p) + n
func Add(p *int64, n int64) { *p += n }
// @ requires acc(p)
// @ ensures acc(p)`
	const body = `
func Use(p *int64) {
    if *p <= 0 { defer Add(p, 1) }
    *p = 5
}
`
	for _, v := range []struct{ post, want string }{
		{"old(*p) <= 0 ? *p == 6 : *p == 5", "proved"},
		{"old(*p) <= 0 ? *p == 5 : *p == 6", "counterexample"},
	} {
		r := checkHeapBranch(t, leaf+"\n// @ ensures "+v.post+body)
		if r.Status != v.want || (v.want == "counterexample" && r.Reason != "heap postcondition") {
			t.Fatalf("wrong conditional defer result: %+v", r)
		}
	}
}

func TestPermissionLossOnOneBranchDoesNotAffectSiblings(t *testing.T) {
	const leaf = `// @ requires acc(p)
// @ ensures true
func Drop(p *int64) {}
// @ requires acc(p)
`
	for _, v := range []struct{ body, want string }{
		{"// @ ensures true\nfunc Use(p *int64,n int64) { if n > 0 { Drop(p); return }; *p = -3 }", "proved"},
		{"// @ ensures true\nfunc Use(p *int64,n int64) { if n > 0 { Drop(p) }; *p = -3 }", "counterexample"},
	} {
		r := checkHeapBranch(t, leaf+v.body)
		if r.Status != v.want || (v.want == "counterexample" && !strings.Contains(r.Reason, "full permission")) {
			t.Fatalf("incorrect path-local resource state: %+v", r)
		}
	}
}

func TestHeapConditionalRefusesResourceArmsAndOtherUnmodeledPaths(t *testing.T) {
	for _, code := range []string{
		"// @ ensures p == q ? acc(p) : acc(q)\nfunc Use(p,q *int64) {}",
		"// @ ensures true ? true\nfunc Use(p *int64) {}",
		"// @ ensures __goproof_heap_conditional(true,true,true)\nfunc Use(p *int64) {}",
		"// @ requires p == nil ? true : true\n// @ ensures true\nfunc Use(p *int64) {}",
		"// @ ensures true\nfunc Use(p *int64) { if false { for {} } }",
		"// @ ensures true\nfunc Use(p *int64) { if true { return; for {} } }",
	} {
		p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte("package inventory\n" + code + "\n")})
		if p != nil || err == nil {
			t.Fatalf("unsupported conditional admitted: %s: %+v %v", code, p, err)
		}
	}
}

func TestHeapPostconditionOnlyChecksSelectedArm(t *testing.T) {
	const spec = `// @ requires acc(p) && *p == 9223372036854775807
// @ ensures acc(p)
// @ ensures (old(*p) < 0 ? *p == old(*p) + 1 : *p == old(*p))
func Use(p *int64) {}`
	if r := checkHeapBranch(t, spec); r.Status != "proved" {
		t.Fatalf("unselected arithmetic must not issue a finite-width boundary failure: %+v", r)
	}
	const need = `// @ requires acc(p) && *p == 9223372036854775807
// @ ensures acc(p)
// @ ensures (old(*p) >= 0 ? old(*p) + 1 > *p : false)
func Use(p *int64) {}`
	if r := checkHeapBranch(t, need); r.Status != "proved" || !strings.Contains(r.Reason, "exact linear") {
		t.Fatalf("selected logical arithmetic must not wrap: %+v", r)
	}
}
