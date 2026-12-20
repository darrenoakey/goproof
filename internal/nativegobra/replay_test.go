package nativegobra

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestReplayRejectsInvalidModel(t *testing.T) {
	x := &front.Expr{Op: "var", Width: 8, Signed: true, Name: "x"}
	z := &front.Expr{Op: "const", Width: 8, Signed: true}
	one := &front.Expr{Op: "const", Width: 8, Signed: true, Bits: 1}
	cmp := func(op string, args ...*front.Expr) *front.Expr { return &front.Expr{Op: op, Args: args} }
	g := front.Goal{Condition: cmp("lt", x, one)}
	f := front.Function{Inputs: []*front.Expr{x}, Assumptions: []*front.Expr{cmp("ge", x, z)}, Goals: []front.Goal{g}}
	for _, bad := range []map[string]uint64{nil, {"x": 255}, {"x": 0}} {
		if err := replay(f, g, bad); err == nil {
			t.Fatalf("accepted invalid model %v", bad)
		}
	}
	if err := replay(f, g, map[string]uint64{"x": 1}); err != nil {
		t.Fatal(err)
	}
	if out := Prove(context.Background(), f); out.Status != "counterexample" || len(out.Parameters) != 1 {
		t.Fatalf("expected counterexample: %+v", out)
	}
}
