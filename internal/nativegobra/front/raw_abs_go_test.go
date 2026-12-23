package front

import (
	"go/ast"
	"testing"
)

// Whatever fails in the contract has one error, and a condition of another kind
// stops the run instead of getting it.
func TestAbsGoReasons(t *testing.T) {
	point := func(reason string) slicePoint { return slicePoint{Obligation: Obligation{Reason: reason}} }
	before := "assertion"
	r := &jumpRun{jumpLane: &jumpLane{}, points: []slicePoint{point(before), point(feCallReason), point(failure(feCallReason, "permission_error"))}}
	absGoReasons(r, 1)
	for i, want := range []string{before, "gobra: precondition_error:go_call_precondition_error", "gobra: precondition_error:go_call_precondition_error"} {
		if r.points[i].Reason != want {
			t.Errorf("point %d has the reason %q, want %q", i, r.points[i].Reason, want)
		}
	}
	if r.err != nil {
		t.Fatal(r.err)
	}
	r.points = append(r.points, point(failure("comparison_error", "incomparable_error")))
	if absGoReasons(r, 3); r.err == nil {
		t.Error("a comparison error was taken for a failed go statement")
	}
}

// Nothing is known of a channel but nil, and a loop forgets the one it assigns.
func TestAbsChannelValues(t *testing.T) {
	r := &jumpRun{jumpLane: &jumpLane{}}
	zero := feLowerings.Zero["chan"]
	if a, b := zero(r, nil).(absChan), zero(r, nil).(absChan); a.t != b.t {
		t.Error("nil channels differ")
	}
	c := absAnyChan(r)
	s := c.fresh(r, "c", jumpState{})
	if now, ok := s.values["c"].(absChan); !ok || now.t == c.t || now.t == zero(r, nil).(absChan).t {
		t.Errorf("a loop head knows the channel: %v", s.values["c"])
	}
	if err := r.logic().Err(); err != nil || r.err != nil {
		t.Fatal(err, r.err)
	}
}

// The predicates of a channel are the same for each direction and differ by element
// type. A one-way channel is no type value, since Gobra forgets the direction.
func TestAbsChannelTypes(t *testing.T) {
	both, out := ast.SEND|ast.RECV, ast.SEND
	ints := func(d ast.ChanDir) *feType { return &feType{Kind: "chan", Elem: feInt, Dir: d} }
	name := func(ch *feType) string { return absChannelInstance(ch, "SendChannel", 0).name }
	if name(ints(both)) != name(ints(out)) {
		t.Error("the direction makes another predicate")
	}
	if name(ints(both)) == name(&feType{Kind: "chan", Elem: feBool, Dir: both}) {
		t.Error("the element type makes no other predicate")
	}
	if _, ok := absTypeKey(ints(both)); !ok {
		t.Error("chan int is not a type value")
	}
	if k, ok := absTypeKey(ints(out)); ok {
		t.Errorf("chan<- int is the type value %q", k)
	}
}
