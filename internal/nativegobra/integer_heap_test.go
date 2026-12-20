package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const integerHeapHelpers = `// @ requires acc(p) && *p == 10
// @ ensures acc(p) && *p == old(*p) + 2
func Add(p *int64) { *p += 2 }
// @ requires acc(p) && *p == 5
// @ ensures acc(p) && *p == old(*p) * 2
func Double(p *int64) { *p *= 2 }
// @ requires acc(p, 1/2)
// @ requires acc(q, 1/2)
// @ ensures acc(p, 1/2)
// @ ensures acc(q, 1/2)
func Borrow(p, q *int64) {}
// @ requires acc(p)
// @ ensures true
func Release(p *int64) {}
`

func TestIntegerHeapDeferTransferAndAliasWitnesses(t *testing.T) {
	for _, tc := range []struct{ name, decl, status, reason string }{
		{"deferred exit heap and LIFO", "// @ requires acc(p)\n// @ ensures acc(p) && *p == 12\nfunc Use(p *int64) { defer Add(p); defer Double(p); *p = 5 }", "proved", "verification condition"},
		{"call-time old snapshot differs from original entry", "// @ requires acc(p) && *p == -19\n// @ ensures acc(p) && *p == 12\nfunc Use(p *int64) { defer Add(p); *p = 10; return }", "proved", "verification condition"},
		{"reversed order fails at actual call", "// @ requires acc(p)\n// @ ensures acc(p)\nfunc Use(p *int64) { defer Double(p); defer Add(p); *p = 5 }", "counterexample", "heap call precondition"},
		{"full deferred borrow unavailable under half", "// @ requires acc(p, 1/2)\n// @ ensures true\nfunc Use(p *int64) { defer Add(p) }", "counterexample", "heap call requires sufficient permission"},
		{"same half cannot be borrowed twice through aliases", "// @ requires acc(p, 1/2) && p == q\n// @ ensures true\nfunc Use(p,q *int64) { Borrow(p,q) }", "counterexample", "heap call requires sufficient permission"},
		{"aliased halves borrow and return exactly full", "// @ requires acc(p) && p == q\n// @ ensures acc(p) && *p == -4\nfunc Use(p,q *int64) { defer Borrow(p,q); *p = -4 }", "proved", "verification condition"},
		{"declared lost permission not regained", "// @ requires acc(p)\n// @ ensures acc(p)\nfunc Use(p *int64) { defer Release(p) }", "counterexample", "postcondition acc exceeds owned permission"},
		{"int64 overflow witnesses signed entry", "// @ requires acc(p) && *p == 9223372036854775807\n// @ ensures acc(p)\nfunc Use(p *int64) { *p += 1 }", "counterexample", "heap integer overflow: add"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte("package inventory\n" + integerHeapHelpers + tc.decl + "\n")})
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Use")
			if r.Status != tc.status || !strings.Contains(r.Reason, tc.reason) {
				t.Fatalf("want %s %q: %+v", tc.status, tc.reason, r)
			}
			if tc.status == "counterexample" && (len(r.Parameters) != 0 || r.AbstractModelKind != "heap" || len(r.AbstractModel) < 2) {
				t.Fatalf("expected explicit abstract entry heap: %+v", r)
			}
			if strings.HasPrefix(tc.name, "same half") && (len(r.AbstractModel) != 3 || r.AbstractModel[0].Value != r.AbstractModel[2].Value) {
				t.Fatalf("expected alias counterexample: %+v", r)
			}
			if strings.HasPrefix(tc.name, "int64 overflow") && r.AbstractModel[1].Value != "9223372036854775807" {
				t.Fatalf("expected numeric max in witness: %+v", r)
			}
		})
	}
}

func TestIntegerHeapRefusesConditionalPermission(t *testing.T) {
	cases := []string{
		"// @ requires p == q || acc(p)\n// @ ensures true\nfunc Use(p,q *int64) {}",
		"// @ requires acc(p)\n// @ ensures *p > 0 ? acc(p) : true\nfunc Use(p *int64) {}",
		"// @ requires acc(p)\n// @ ensures true\nfunc Use(p *int64) { if *p > 0 { for { defer Add(p) } } }",
	}
	for _, src := range cases {
		p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte("package inventory\n" + integerHeapHelpers + src + "\n")})
		if p != nil || err == nil {
			t.Fatalf("conditional heap syntax must not be approximated: %+v %v", p, err)
		}
	}
}

func TestHeapDeferredValueCaptureVersusCalleeEntry(t *testing.T) {
	const prefix = `package inventory
// @ requires acc(p) && *p == 10 && n == 2
// @ ensures acc(p) && *p == old(*p) + n
func Add(p *int, n int) { *p += n }
// @ requires acc(p) && *p == 2
// @ ensures acc(p) && *p == `
	for _, c := range []struct{ goal, want string }{{"12", "proved"}, {"20", "counterexample"}} {
		src := prefix + c.goal + "\nfunc Use(p *int) { defer Add(p, *p); *p = 10 }\n"
		p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte(src)})
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Use")
		if r.Status != c.want {
			t.Fatalf("expected capture of 2 with exit heap 10, goal %s: %+v", c.goal, r)
		}
		if c.want == "counterexample" && r.Reason != "heap postcondition" {
			t.Fatalf("expected postcondition, not failing requires: %+v", r)
		}
	}
}
