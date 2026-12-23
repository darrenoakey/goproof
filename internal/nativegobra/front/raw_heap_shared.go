package front

// Variables declared with @ are memory (INTEGRATION.md section 1). Such a
// variable keeps its own type, and the executor's variable of its name holds
// the REFERENCE from the declaration on, never the value. The frontend gives
// its places the keys mem:name, mem:sel and mem:index, and un:&:mem for an
// address; heapVariable (raw_heap_cells.go) is where such a place starts, so
// reads, stores, addresses and acc(&x) are the same code as for a pointer.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import "go/ast"

// heapDeclare is Declares: from its declaration on the variable is a cell,
// owned in full, with the initial value or the zero. The frontend has refused
// several names, _, a call or an allocation as the value, and a value that
// does not fit the type; it binds the reference under the name. The value is
// read in the state before the variable exists.
func heapDeclare(r *jumpRun, id *ast.Ident, t *feType, value ast.Expr, s jumpState) (any, jumpState) {
	if feBad(t) {
		heapRefuse(r, id.Pos(), "a shared variable of a type that was not checked")
		return heapPointer{}, s
	}
	var v any
	if value != nil {
		if v = r.value(value, s); r.err != nil {
			return heapPointer{}, s
		}
	}
	p, s := heapAllocate(r, t, v, s, id.Pos())
	return p, s
}
