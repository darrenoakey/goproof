package nativegobra_test

import (
	"context"
	"math/big"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawIntegerHeapMathIsNotCheckedGoOverflow(t *testing.T) {
	const source = `package warehouse
requires acc(p) && *p == 9223372036854775807
ensures acc(p) && *p == old(*p) + 1
func Grow(p *int64) { *p += 1 }
`
	for _, variant := range []struct {
		name, src, status, detail string
		checked                   bool
	}{
		{"mathematical addition beyond signed64", source, "proved", "no Go overflow guarantee", false},
		{"false mathematical bound", strings.Replace(source, "*p == old(*p) + 1", "*p <= old(*p)", 1), "counterexample", "heap postcondition", false},
		{"checked errors on the actual machine overflow", source, "counterexample", "heap integer overflow: add", true},
	} {
		t.Run(variant.name, func(t *testing.T) {
			p, err := front.LoadGobraSnapshot("limits.gobra", []byte(variant.src), front.RawOptions{Overflow: variant.checked})
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Grow")
			if r.Status != variant.status || !strings.Contains(r.Reason, variant.detail) {
				t.Fatalf("want %s %q: %+v", variant.status, variant.detail, r)
			}
		})
	}
}

func TestRawHeapUnboundedEntryWitnessIsNeverTruncated(t *testing.T) {
	const src = `package warehouse
requires acc(p) && *p > 9223372036854775807
ensures acc(p) && *p <= 9223372036854775807
func Inspect(p *int64) {}`
	p, err := front.LoadGobraFile("wide.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Inspect")
	if r.Status != "counterexample" || r.AbstractModelKind != "heap-mathematical" || len(r.Parameters) != 0 || len(r.AbstractModel) != 2 {
		t.Fatalf("want a replayed mathematical model, not a Go input: %+v", r)
	}
	n, ok := new(big.Int).SetString(r.AbstractModel[1].Value, 10)
	if !ok || n.IsInt64() || n.Sign() != 1 {
		t.Fatalf("unbounded model value was truncated: %+v", r)
	}
}

func TestRawHeapNonlinearAndGhostRemainFailClosed(t *testing.T) {
	const src = `package warehouse
requires acc(p)
ensures acc(p) && *p == old(*p)*(amount + 1)
func Scale(p *int, amount int) { *p *= amount }`
	p, err := front.LoadGobraFile("nonlinear.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Scale")
	if r.Status != "unknown" || !strings.Contains(r.Reason, "unsupported nonlinear") {
		t.Fatalf("unhandled nonlinear obligation must remain unknown: %+v", r)
	}
	for _, bad := range []string{strings.Replace(src, "p *int", "p *integer", 1), strings.Replace(src, "func Scale", "ghost func Scale", 1)} {
		p, err := front.LoadGobraFile("ghost.gobra", []byte(bad))
		if p != nil || err == nil {
			t.Fatalf("ghost/typed mathematical source must not be approximated: %+v %v", p, err)
		}
	}
}

func TestRawHeapReturnChecksButDoesNotExecuteSuffix(t *testing.T) {
	const prefix = `package orders
requires acc(p) && *p == 5
ensures acc(p) && *p == 7
func AddTwo(p *int) { *p += 2 }
requires acc(p)
ensures acc(p) && *p == `
	for _, tc := range []struct{ post, want string }{{"7", "proved"}, {"9", "counterexample"}} {
		program := prefix + tc.post + `
func Close(p *int) {
    defer AddTwo(p)
    *p = 5
    return
    *p = 7
    defer AddTwo(p)
}
`
		p, err := front.LoadGobraFile("return.gobra", []byte(program))
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Close")
		if r.Status != tc.want || (tc.want == "counterexample" && r.Reason != "heap postcondition") {
			t.Fatalf("wanted %s at normal exit: %+v", tc.want, r)
		}
	}
}
