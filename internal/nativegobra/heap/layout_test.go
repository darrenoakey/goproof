package heap

import (
	"context"
	"fmt"
	"testing"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/bv"
)

func TestLayoutsRepresentEveryNilAndAliasPattern(t *testing.T) {
	for n, want := range map[int]int{1: 2, 2: 5, 3: 15} {
		ls := layouts(n)
		got := map[string]bool{}
		for _, l := range ls {
			got[fmt.Sprint(l.References)] = true
		}
		if len(ls) != want || len(got) != want {
			t.Fatalf("unexpected layouts for %d formals: %v", n, ls)
		}
		forConcreteRefs(n, func(refs []int) {
			key := fmt.Sprint(canonical(refs))
			if !got[key] {
				t.Fatalf("missing concrete pattern %v, canonical %s", refs, key)
			}
		})
	}
}

func forConcreteRefs(n int, check func([]int)) {
	refs := make([]int, n)
	var visit func(int)
	visit = func(i int) {
		if i == n {
			check(refs)
			return
		}
		for ref := 0; ref <= n; ref++ {
			refs[i] = ref
			visit(i + 1)
		}
	}
	visit(0)
}

func canonical(refs []int) []int {
	canonical := map[int]int{0: 0}
	out := make([]int, len(refs))
	for i, r := range refs {
		if _, ok := canonical[r]; !ok {
			canonical[r] = len(canonical)
		}
		out[i] = canonical[r]
	}
	return out
}

func TestNativeBooleanCellVCs(t *testing.T) {
	wants := map[string]string{
		"SetWithThreeFractions": "", "CopyFlag": "", "Toggle": "", "Observe": "", "SetWithJoinedPermission": "", "SetAndFrame": "", "OptionalNilProbe": "", "FramedPrecondition": "",
		"MissingWriteFraction":       "heap write requires full permission",
		"MissingReadPermission":      "heap read requires positive permission",
		"NilWrite":                   "heap write requires nonnull pointer",
		"IncorrectAliasFrame":        "heap postcondition",
		"DoubleSpend":                "heap postcondition acc exceeds owned permission",
		"InconsistentAliasOwnership": "inconsistent requires",
		"UnprovedInitialValue":       "heap postcondition",
	}
	for name, f := range lowerFlags(t) {
		t.Run(name, func(t *testing.T) {
			want, ok := wants[name]
			if !ok {
				t.Fatal("fixture missing expected outcome")
			}
			if got := firstFail(t, f); got != want {
				t.Fatalf("got %q, want %q", got, want)
			}
		})
		delete(wants, name)
	}
	if len(wants) > 0 {
		t.Fatalf("fixtures missing: %v", wants)
	}
}

func firstFail(t *testing.T, f Function) string {
	t.Helper()
	seen := map[*Expr]*bv.Expr{}
	ins, pre := convertAll(seen, f.Inputs), convertAll(seen, f.Assumptions)
	if !satisfiable(t, ins, pre) {
		return "inconsistent requires"
	}
	if len(f.Goals) == 0 {
		t.Fatal("no verification conditions")
	}
	for _, g := range f.Goals {
		neg := &bv.Expr{Op: "not", Args: []*bv.Expr{convert(seen, g.Condition)}}
		if satisfiable(t, ins, append(pre, neg)) {
			if g.Position.Line == 0 {
				t.Fatalf("missing source position for %s", g.Reason)
			}
			return g.Reason
		}
	}
	return ""
}

func satisfiable(t *testing.T, ins, constraints []*bv.Expr) bool {
	t.Helper()
	r, err := bv.Find(context.Background(), ins, constraints)
	if err != nil {
		t.Fatal(err)
	}
	if r.Status != solver.SAT && r.Status != solver.UNSAT {
		t.Fatalf("no decision: %+v", r)
	}
	return r.Status == solver.SAT
}

func convertAll(seen map[*Expr]*bv.Expr, es []*Expr) []*bv.Expr {
	out := make([]*bv.Expr, len(es))
	for i, e := range es {
		out[i] = convert(seen, e)
	}
	return out
}

func convert(seen map[*Expr]*bv.Expr, e *Expr) *bv.Expr {
	if v := seen[e]; v != nil {
		return v
	}
	v := &bv.Expr{Op: e.Op, Width: e.Width, Signed: e.Signed, Bits: e.Bits, Name: e.Name}
	seen[e] = v
	v.Args = convertAll(seen, e.Args)
	return v
}
