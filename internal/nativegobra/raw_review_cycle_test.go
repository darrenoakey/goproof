package nativegobra_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// Every call graph of three functions, with every choice of the bodies that
// hold, with at most one function that has not the cycle rule, asked for in
// three orders. A function may be proved exactly if every body it reaches holds,
// its own included, and no cycle it reaches has a function without the rule.
// That is computed here from the graph alone.
func TestReviewCyclesOfThreeFunctions(t *testing.T) {
	const n = 3
	names := [n]string{"f", "g", "h"}
	query := func(v uint64) front.Query {
		return front.Query{Assumptions: []*front.Expr{{Op: "const", Bits: v}}}
	}
	proved, cyclic := 0, 0
	for graph := range 1 << (n * n) {
		var reach [n][n]bool
		var calls [n][]string
		for i := range n {
			for j := range n {
				if graph>>(i*n+j)&1 == 1 {
					reach[i][j] = true
					calls[i] = append(calls[i], names[j])
				}
			}
		}
		for k := range n {
			for i := range n {
				for j := range n {
					reach[i][j] = reach[i][j] || reach[i][k] && reach[k][j]
				}
			}
		}
		for good := range 1 << n {
			for without := range n + 1 { // n: all have the rule
				var functions []front.Function
				var want [n]bool
				for i := range n {
					point := query(1) // the negated goal has a solution
					if good>>i&1 == 1 {
						point = query(0)
					}
					functions = append(functions, front.Function{Name: names[i], Mathematical: true, CycleRule: i != without, Dependencies: calls[i],
						Loops: &front.LoopVerification{Entry: query(1), Obligations: []front.Obligation{{Reason: "assertion", Proof: point}}}})
					want[i] = true
					for j := range n {
						if j != i && !reach[i][j] {
							continue
						}
						// j is bad by itself, or lies on a cycle with the function without the rule.
						bad := good>>j&1 == 0 || without < n && reach[j][without] && reach[without][j]
						want[i] = want[i] && !bad
					}
				}
				for first := range n {
					p := nativegobra.NewProver(functions)
					for k := range n {
						i := (first + k) % n
						out := p.Prove(context.Background(), names[i])
						if (out.Status == "proved") != want[i] {
							t.Fatalf("calls %v, good %03b, without the rule %d, first %s: %s is %s (%s), may be proved: %v",
								calls, good, without, names[first], names[i], out.Status, out.Reason, want[i])
						}
						if want[i] {
							proved++
							if reach[i][i] {
								cyclic++
							}
						}
					}
				}
			}
		}
	}
	if proved == 0 || cyclic == 0 {
		t.Fatalf("nothing was proved, or no cycle was: %d, %d", proved, cyclic)
	}
}
