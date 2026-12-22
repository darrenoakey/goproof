package front

import "maps"

// The heap store at a function's entry: RESOURCES.md section 8a
// (FINDINGS.md F8). A lane that makes its store on first use passes the
// executor's "has a store" check with none, and a loop body can then create
// one that leaving the loop drops. So heap puts an empty store under "heap"
// at the entry of EVERY function it lowers, before any clause is read.
// A missing store can then never mean "nothing is held" by default.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

// heapEntry is heap's implementation of feLowering.Entry: the state with an
// empty heap store. It is called before the parameters and the requires.
// The stores map is copied first: a state is never changed in place, since
// the entry state is the one every path starts from and old reads it.
func heapEntry(r *jumpRun, s jumpState) jumpState {
	if _, ok := heapOf(s); ok {
		return s // already there: a caller that made it keeps its store
	}
	s.stores = maps.Clone(s.stores)
	if s.stores == nil {
		s.stores = map[string]jumpStore{}
	}
	s.stores[heapLane] = HeapEmpty(r.logic())
	return s
}
