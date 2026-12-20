package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawConditionalHeapOwnershipAndExactSites(t *testing.T) {
	const start = `package inventory
requires acc(p, 1/2) && acc(q, 1/2)
ensures acc(p, 1/2) && acc(q, 1/2)
`
	for _, tc := range []struct {
		name, want, post, cond, reason string
		alias                          bool
		line, col                      int
	}{
		{"alias-only write", "proved", "p == q ? *q : *p == old(*p)", "p == q", "verification condition", false, 5, 1},
		{"distinct write rejected", "counterexample", "true", "p != q", "write requires full permission", false, 6, 15},
		{"wrong alias arm", "counterexample", "p == q ? !*q : *p == old(*p)", "p == q", "heap postcondition", true, 4, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code := start + "ensures " + tc.post + "\nfunc Arrange(p, q *bool) {\n  if " + tc.cond + " { *p = true }\n}\n"
			p, err := front.LoadGobraFile("inventory.gobra", []byte(code))
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Arrange")
			if r.Status != tc.want || !strings.Contains(r.Reason, tc.reason) || r.Position.Filename != "inventory.gobra" || r.Position.Line != tc.line || r.Position.Column != tc.col {
				t.Fatalf("want %s (%s) at %d:%d: %+v", tc.want, tc.reason, tc.line, tc.col, r)
			}
			if r.Status == "counterexample" {
				m := map[string]string{}
				for _, arg := range r.AbstractModel {
					m[arg.Name] = arg.Value
				}
				if r.AbstractModelKind != "heap" || m["p"] == "" || m["q"] == "" || (m["p"] == m["q"]) != tc.alias {
					t.Fatalf("wrong alias witness: %+v", r)
				}
			}
		})
	}
}

func TestRawCheckedHeapDeferredConditionalContract(t *testing.T) {
	const src = `package inventory
requires acc(p) && *p == 5
ensures acc(p) && *p == old(*p) + 1
func Raise(p *int) { *p += 1 }
requires acc(p)
ensures acc(p) && (old(*p) <= 0 ? *p == 6 : *p == 5)
func Set(p *int) {
  if *p <= 0 { defer Raise(p) }
  *p = 5
}
`
	for _, tc := range []struct{ input, want string }{{src, "proved"}, {strings.Replace(src, "? *p == 6", "? *p == 5", 1), "counterexample"}} {
		p, err := front.LoadGobraSnapshot("deferred.gobra", []byte(tc.input), front.RawOptions{Overflow: true})
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Set")
		if r.Status != tc.want || (r.Status == "counterexample" && (r.Position.Line != 6 || r.Position.Column != 1 || r.Reason != "heap postcondition")) {
			t.Fatalf("want %s with original contract site: %+v", tc.want, r)
		}
	}
	p, err := front.LoadGobraFile("unchecked.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Set")
	if r.Status != "proved" || !strings.Contains(r.Reason, "raw mathematical heap") {
		t.Fatalf("unchecked and checked arithmetic must remain distinguished: %+v", r)
	}
}

func TestRawHeapRefusesUnmodeledOrMalformedSyntax(t *testing.T) {
	for _, tc := range []struct{ source, fragment string }{
		{"ensures true ? acc(p) : true\nfunc F(p *bool) {}", "unsupported heap expression"},
		{"requires true ? true : false\nensures true\nfunc F(p *bool) {}", "unsupported token in raw requires clause"},
		{"ensures true ? false\nfunc F(p *bool) {}", "invalid heap assertion syntax"},
		{"ensures acc(p)\nfunc F(p *bool) { assert false }", "raw heap body assertions are unsupported"},
		{"ensures acc(p)\nfunc F(p *bool) { if false { for {} } }", "unsupported token for"},
		{"ensures acc(p)\nfunc F(p *bool) {}\nfunc Other() {}", "homogeneous package"},
		{"ensures acc(p)\nfunc F(p *bool) {}\nensures true", "raw contract must immediately precede"},
		{"ensures acc(p)\nfunc F(p *bool) { return; *p = true }", "after an explicit return"},
		{"ensures acc(p)\nfunc F(p *bool) { *p = true ? true : false }", "unsupported token ILLEGAL"},
	} {
		p, err := front.LoadGobraFile("refused.gobra", []byte("package refused\n"+tc.source+"\n"))
		if p != nil || err == nil || !strings.Contains(err.Error(), tc.fragment) {
			t.Errorf("want fail-closed %q: %+v %v", tc.fragment, p, err)
		}
	}
}
