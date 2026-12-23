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
// or one for each field, owned in full, with the initial value or the zero.
// The frontend has refused several names, _, a call or an allocation as the
// value, and a value that does not fit the type; it binds the reference under
// the name. The value is read in the state before the variable exists.
func heapDeclare(r *jumpRun, id *ast.Ident, t *feType, value ast.Expr, s jumpState) (any, jumpState) {
	if feBad(t) {
		heapRefuse(r, id.Pos(), "a shared variable of a type that was not checked")
		return heapPointer{}, s
	}
	values := map[string]any{}
	if value != nil && heapArrayMoved(r, value, t) || value != nil && !heapInitial(r, value, t, "", s, values) {
		return heapPointer{}, s
	}
	p, s := heapAllocate(r, t, values, s, id.Pos())
	if r.err == nil {
		heapNotNil(r, p.ref, t)
	}
	return p, s
}

// heapNotNil says that new memory of type t at ref is not nil, as Gobra does
// where it initializes a variable declared with @ and where it allocates the
// array of a slice literal (TypeEncoding.scala:119-146): of a struct by its
// fields (StructEncoding.scala:78), of anything else itself. It is not for
// new, & of a literal and make, of which Gobra does not say it (PROOFS2.md,
// P17). It is true in every execution, since ref is a new constant.
func heapNotNil(r *jumpRun, ref HeapRef, t *feType) {
	b, u := r.logic(), feUnder(feSingle(t))
	if u.Kind != "struct" {
		r.always(b.Not(b.Eq(ref.t, HeapNilRef(b).t)))
		return
	}
	for i, f := range u.Fields {
		field, facts := HeapField(b, ref, i, nil)
		r.always(facts...)
		heapNotNil(r, field.Ref, f.Type)
	}
}
