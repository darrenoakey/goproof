package front

import (
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

// TestCollectionsSliceDropsFirst pins review finding F12: xs[a:b] drops
// first and takes b - a of what is left (Desugar.scala:2886-2891). With
// len(xs) == 3, len(xs[-1:2]) is 3; the take-first form gives 2 and would
// prove `len(xs[-1:2]) == 2`, a false proof. The test calls collSliceTerm,
// the one place the lowering builds a slice term, and evaluates its length
// on a concrete sequence through the solver's replay, in one builder, so the
// order is checked without the executor, which has no entry point yet.
// Not compiled and not run.
func TestCollectionsSliceDropsFirst(t *testing.T) {
	b := logic.NewBuilder()
	intS := logic.IntSort()
	xs := b.SeqLit(intS, b.Int(10), b.Int(11), b.Int(12))
	length := func(term *logic.Term) int64 {
		t.Helper()
		if err := b.Err(); err != nil {
			t.Fatal(err)
		}
		v, err := (&logic.Model{Consts: map[string]logic.Value{}}).Eval(b.SeqLen(term))
		if err != nil {
			t.Fatalf("the length of %s does not evaluate: %v", term, err)
		}
		n, ok := v.Int()
		if !ok {
			t.Fatalf("the length of %s is not an integer: %s", term, v)
		}
		return n.Int64()
	}
	// What the lowering builds: upstream's form.
	rows := []struct {
		name   string
		lo, hi int64
		want   int64
	}{
		{"xs[-1:2], both bounds, a negative", -1, 2, 3},
		{"xs[1:3], both bounds", 1, 3, 2},
		{"xs[-100:100], clamped both ways", -100, 100, 3},
		{"xs[100:-100], empty", 100, -100, 0},
	}
	for _, row := range rows {
		if got := length(collSliceTerm(b, xs, b.Int(row.lo), b.Int(row.hi))); got != row.want {
			t.Errorf("%s: want length %d, got %d", row.name, row.want, got)
		}
	}
	if got := length(collSliceTerm(b, xs, b.Int(1), nil)); got != 2 {
		t.Errorf("xs[1:]: want length 2, got %d", got)
	}
	if got := length(collSliceTerm(b, xs, nil, b.Int(2))); got != 2 {
		t.Errorf("xs[:2]: want length 2, got %d", got)
	}
	if got := length(collSliceTerm(b, xs, nil, nil)); got != 3 {
		t.Errorf("xs[:]: want length 3, got %d", got)
	}
	// The form that must not be built, for contrast: it gives 2, not 3.
	if got := length(b.SeqDrop(b.SeqTake(xs, b.Int(2)), b.Int(-1))); got != 2 {
		t.Errorf("take first, the wrong form: expected it to give the false 2, got %d", got)
	}
}
