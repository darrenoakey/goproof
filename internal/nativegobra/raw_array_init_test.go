package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const positiveArrayInitializer = `package warehouse
ensures forall j int :: 0 <= j && j < len(cells) ==> cells[j] == amount
func Fill(amount int) (cells [17]int) {
  share cells
  invariant 0 <= p && p <= len(cells)
  invariant forall q int :: 0 <= q && q < len(cells) ==> acc(&cells[q])
  invariant forall q int :: 0 <= q && q < p ==> cells[q] == amount
  for p := 0; p < len(cells); p++ {
    cells[p] = amount
  }
}
`

func TestRawArrayInitializerIndependentCellAndPermissionInduction(t *testing.T) {
	for _, tc := range []struct{ name, source, want, reason string }{
		{"fresh shared parameter-fill", positiveArrayInitializer, "proved", "9 exact independent"},
		{"exclusive fill", strings.Replace(strings.Replace(positiveArrayInitializer, "  share cells\n", "", 1), "  invariant forall q int :: 0 <= q && q < len(cells) ==> acc(&cells[q])\n", "", 1), "proved", "7 exact independent"},
		{"wrong postcondition", strings.Replace(positiveArrayInitializer, "cells[j] == amount", "cells[j] == 5", 1), "unknown", "initializer quantified postcondition"},
		{"wrong write commits no proof", strings.Replace(positiveArrayInitializer, "cells[p] = amount", "cells[p] = 5", 1), "unknown", "initializer prefix preservation at written cell"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadGobraFile("init.gobra", []byte(tc.source))
			if err != nil || len(p.Functions) != 1 {
				t.Fatalf("want lowered initializer, got %+v %v", p, err)
			}
			f := p.Functions[0]
			if len(f.Goals) < 7 || len(f.Inputs) > 5 {
				t.Fatalf("expected real VCs and symbolic cell instead of 17 enumerated cells: %+v", f)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Fill")
			if r.Status != tc.want || !strings.Contains(r.Reason, tc.reason) {
				t.Fatalf("want %s (%s): %+v", tc.want, tc.reason, r)
			}
		})
	}
}

func TestRawArrayInitializerUnmodeledShapeRemainsUnsupported(t *testing.T) {
	for _, edit := range [][2]string{
		{"acc(&cells[q])", "acc(&cells[q], 1/2)"},
		{"q < len(cells) ==> acc", "q < 4 ==> acc"},
		{"q < p ==> cells[q]", "q <= p ==> cells[q]"},
		{"cells[p] = amount", "cells[p] = cells[p]"},
		{"p++", "p += 2"},
		{"cells[p] = amount", "cells[p] = amount; cells[0] = 5"},
		{"  invariant 0 <= p && p <= len(cells)\n", ""},
	} {
		p, err := front.LoadGobraFile("refused.gobra", []byte(strings.Replace(positiveArrayInitializer, edit[0], edit[1], 1)))
		if p != nil || err == nil {
			t.Fatalf("cannot approximate %q: %+v %v", edit, p, err)
		}
	}
}
