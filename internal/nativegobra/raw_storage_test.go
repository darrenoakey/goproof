package nativegobra_test

import (
	"context"
	"math/big"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawCheckedArrayIndependentCellModel(t *testing.T) {
	for _, tc := range []struct{ body, want string }{
		{"return values[0]", "proved"},
		{"return values[0] + values[1]", "counterexample"},
	} {
		code := "package warehouse\nfunc Total(values [2]int8) int8 { " + tc.body + " }\n"
		p, err := front.LoadGobraSnapshot("array.gobra", []byte(code), front.RawOptions{Overflow: true})
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Total")
		if r.Status != tc.want {
			t.Fatalf("want %s: %+v", tc.want, r)
		}
		if tc.want == "counterexample" {
			if len(r.Parameters) != 2 || r.Parameters[0].Name != "values[0]" || r.Parameters[1].Name != "values[1]" || r.Reason != "integer overflow: add" {
				t.Fatalf("expected independent array bindings: %+v", r)
			}
			a, ok := new(big.Int).SetString(r.Parameters[0].Value, 10)
			b, ok2 := new(big.Int).SetString(r.Parameters[1].Value, 10)
			if !ok || !ok2 {
				t.Fatalf("non-integer witness: %+v", r)
			}
			sum := new(big.Int).Add(a, b)
			if sum.Cmp(big.NewInt(-128)) >= 0 && sum.Cmp(big.NewInt(127)) <= 0 {
				t.Fatalf("witness does not overflow: %+v", r)
			}
		}
	}
}

func TestRawCheckedUnsupportedArrayOperations(t *testing.T) {
	for _, tc := range []struct{ src, detail string }{
		{"func F(a [1]int,i int) int { return a[i] }", "fixed constant index"},
		{"func F(a [1]int) int { return a[1] }", "out of bounds"},
		{"func F(a [1]int) int { a[0] = 2; return a[0] }", "assignment requires a nonreserved scalar name"},
		{"func F(a [99]int) int { return a[0] }", "unsupported parameter"},
		{"func F(a []int) int { return a[0] }", "unsupported raw Gobra scalar parameter or result type"},
	} {
		p, err := front.LoadGobraSnapshot("array.gobra", []byte("package warehouse\n"+tc.src+"\n"), front.RawOptions{Overflow: true})
		if p != nil || err == nil || !strings.Contains(err.Error(), tc.detail) {
			t.Fatalf("want %q: %+v %v", tc.detail, p, err)
		}
	}
}

func TestRawCheckedIntegerPointerReturnWitness(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{{"*p", "proved"}, {"*p+1", "counterexample"}} {
		code := "package inventory\nrequires acc(p)\nfunc Quantity(p *int) int { return " + tc.expr + " }\n"
		p, err := front.LoadGobraSnapshot("pointer.gobra", []byte(code), front.RawOptions{Overflow: true, Int32: true})
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Quantity")
		if r.Status != tc.want {
			t.Fatalf("want %s: %+v", tc.want, r)
		}
		if tc.want == "counterexample" && (r.AbstractModelKind != "heap" || len(r.AbstractModel) != 2 || r.AbstractModel[1].Value != "2147483647" || len(r.Parameters) != 0) {
			t.Fatalf("want 32-bit max signed entry countermodel: %+v", r)
		}
	}
}
