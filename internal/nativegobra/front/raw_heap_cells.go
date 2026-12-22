package front

// Heap's cells for the abstraction lane: absCells, declared in
// raw_abs_fold.go and requested in abstraction/REQUESTS.md section 1. The
// abstraction lane multiplies the amounts and keeps predicate instances in
// its own store, "abs"; this file is only the locations: acc of a pointer,
// a field, an element. docs/parity-lanes/heap/RESOURCES.md sections 2 to 5.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapCells is absCells. The abstraction lane owns the variable: when it
// takes this branch it sets absLocations = heapCells{} in ITS init, since
// absLocations is declared in its raw_abs_lower.go and this branch does not
// declare it.
type heapCells struct{}

// heapTerm is the logic term of a value the executor holds: a sliceInt, a
// sliceBool, or a lane value that gives its term.
func heapTerm(r *jumpRun, e ast.Expr, s jumpState) *logic.Term {
	switch v := r.value(e, s).(type) {
	case sliceInt:
		return r.intTerm(v)
	case sliceBool:
		return r.boolTerm(v)
	case interface{ term(*jumpRun) *logic.Term }:
		return v.term(r)
	}
	r.stop(unsupported(e.Pos(), "heap: %s has no value this lane can read as a term", feExprStem(e)))
	return r.logic().Fresh("heap:none", logic.IntSort())
}

// heapLocOf is the location a target names, with the facts of its reference
// term. A target is what acc's first argument addresses, after access()
// split it: &x.f, &*p, &a[i], or a pointer p itself (acc(p) is acc(&*p)).
// It refuses ghost pointers, which are not heap references.
func heapLocOf(r *jumpRun, e ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	e = feUnparen(e)
	b := r.logic()
	if x, ok := e.(*ast.UnaryExpr); ok && x.Op == token.AND {
		return heapAddressOf(r, x.X, s)
	}
	t := feTypeOf(r, e)
	if feBad(t) || !feIsPointer(t) {
		r.stop(unsupported(e.Pos(), "heap: acc of %s, which is not a pointer", feExprStem(e)))
		return HeapLoc{}, nil, false
	}
	if t.Kind == "gpointer" {
		r.stop(unsupported(e.Pos(), "heap: acc of a ghost pointer is not a heap location"))
		return HeapLoc{}, nil, false
	}
	ref, err := HeapRefOf(heapTerm(r, e, s), e.Pos())
	if err != nil {
		r.stop(err)
		return HeapLoc{}, nil, false
	}
	return HeapLoc{Ref: ref, Sort: heapElemSort(r, t.Elem, e.Pos())}, nil, true
}

// heapAddressOf is `&x` for a dereference, a field or an element. A local
// variable without the address-of is refused: it has no heap cell here.
func heapAddressOf(r *jumpRun, x ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	x = feUnparen(x)
	b := r.logic()
	at := x.Pos()
	switch v := x.(type) {
	case *ast.StarExpr: // &*p is p
		return heapLocOf(r, v.X, s)
	case *ast.SelectorExpr: // &p.f or &s.f
		base := feTypeOf(r, v.X)
		if feBad(base) {
			r.stop(unsupported(at, "heap: & of a field of %s, which was not checked", v.X))
			return HeapLoc{}, nil, false
		}
		if base.Kind == "gpointer" || feUnder(base).Kind == "gpointer" {
			r.stop(unsupported(at, "heap: & of a field through a ghost pointer"))
			return HeapLoc{}, nil, false
		}
		if !feIsPointer(base) { // an addressable struct variable is not in this slice
			r.stop(unsupported(at, "heap: & of a field of a value that is not a pointer"))
			return HeapLoc{}, nil, false
		}
		fields := feUnder(base.Elem).Fields
		index, field := -1, feType(nil)
		for i := range fields {
			if fields[i].Name == v.Sel.Name {
				index, field = i, fields[i].Type
				break
			}
		}
		if index < 0 {
			r.stop(unsupported(at, "heap: %s has no field %s", base.Elem, v.Sel.Name))
			return HeapLoc{}, nil, false
		}
		ref, err := HeapRefOf(heapTerm(r, v.X, s), at)
		if err != nil {
			r.stop(err)
			return HeapLoc{}, nil, false
		}
		loc, facts := HeapField(b, ref, index, heapElemSort(r, field, at))
		return loc, facts, true
	case *ast.IndexExpr: // &a[i], a an array in memory or a slice
		return heapElementOf(r, v, s)
	}
	r.stop(unsupported(at, "heap: & of %s, which is not a heap location", feExprStem(x)))
	return HeapLoc{}, nil, false
}

// heapElementOf is &a[i]. a is ALWAYS reduced to the array in memory: for a
// slice, elem(sarray(s), soffset(s) + i) with the array's bounds
// (INTEGRATION.md section 3). A slice value is a heapSlice with those terms.
func heapElementOf(r *jumpRun, v *ast.IndexExpr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	b := r.logic()
	at := v.Pos()
	base := feTypeOf(r, v.X)
	if feBad(base) {
		r.stop(unsupported(at, "heap: an element of %s, which was not checked", v.X))
		return HeapLoc{}, nil, false
	}
	elem := heapElemSort(r, feUnder(base).Elem, at)
	i := heapTerm(r, v.Index, s)
	switch u := feUnder(base); u.Kind {
	case "array":
		if !feIsPointer(base) {
			r.stop(unsupported(at, "heap: & of an element of an array that is not in memory"))
			return HeapLoc{}, nil, false
		}
		ref, err := HeapRefOf(heapTerm(r, v.X, s), at)
		if err != nil {
			r.stop(err)
			return HeapLoc{}, nil, false
		}
		n := u.Len
		loc, facts, err := HeapElement(b, ref, i, b.BigInt(n), elem, at)
		if err != nil {
			r.stop(err)
			return HeapLoc{}, nil, false
		}
		return loc, facts, true
	case "slice", "ghostslice":
		sv, ok := r.value(v.X, s).(heapSlice)
		if !ok {
			r.stop(unsupported(at, "heap: a slice value this lane did not make"))
			return HeapLoc{}, nil, false
		}
		loc, facts, err := HeapSliceElement(b, sv.array, sv.offset, i, sv.length, elem, at)
		if err != nil {
			r.stop(err)
			return HeapLoc{}, nil, false
		}
		return loc, facts, true
	}
	r.stop(unsupported(at, "heap: & of an element of a %s", u.Kind))
	return HeapLoc{}, nil, false
}

// heapElemSort is the sort of a cell's value. Scalars are Int and Bool; a
// pointer is Ref; a struct in memory is Ref; anything else is refused.
func heapElemSort(r *jumpRun, t *feType, at token.Pos) *logic.Sort {
	b := r.logic()
	if feBad(t) {
		r.stop(unsupported(at, "heap: a cell of a type that was not checked"))
		return logic.IntSort()
	}
	u := feUnder(t)
	switch {
	case feIsPointer(t), u.Kind == "array", u.Kind == "struct":
		return heapRefSort()
	case u.Kind == "slice", u.Kind == "ghostslice":
		return heapSliceSort(r, u, at)
	}
	switch feScalar(t) {
	case "int":
		return logic.IntSort()
	case "bool":
		return logic.BoolSort()
	}
	r.stop(unsupported(at, "heap: a cell of type %s is not in this slice", t))
	return logic.IntSort()
}

// heapSliceSort is the sort of a slice value: Ref for the array and Int for
// the offset and the length, as one product. Until logic has products, a
// slice is carried as a Go value (heapSlice) and never stored in a cell.
func heapSliceSort(r *jumpRun, u *feType, at token.Pos) *logic.Sort {
	r.stop(unsupported(at, "heap: a slice stored in a cell is not in this slice"))
	return logic.IntSort()
}

// heapSlice is a slice value: the array it is a view of, the offset and the
// length. It is a jumpValue, so it can sit in jumpState.values.
type heapSlice struct {
	array  HeapRef
	offset *logic.Term
	length *logic.Term
}

func (v heapSlice) key() string {
	return "slice(" + v.array.t.Key() + "," + v.offset.Key() + "," + v.length.Key() + ")"
}

func (v heapSlice) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, v)
}

// heapPointer is a pointer value: its reference term. It is a jumpValue.
type heapPointer struct {
	ref HeapRef
}

func (v heapPointer) key() string { return "ptr(" + v.ref.t.Key() + ")" }

func (v heapPointer) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, v)
}

func (v heapPointer) term(r *jumpRun) *logic.Term { return v.ref.t }

// amount reads a permission amount, as absCells asks. An amount is a
// RatSort term; a wildcard is wild == true with t nil. The context decides
// whether an integer expression is a permission (1/2): feConstOf and the
// checker's context give it, as the frontend's own value does.
func (heapCells) amount(r *jumpRun, e ast.Expr, read jumpState) (t *logic.Term, wild bool) {
	e = feUnparen(e)
	if id, ok := e.(*ast.Ident); ok && id.Name == "_" {
		return nil, true
	}
	if f, ok := e.(*feForm); ok && f.Op == "wildcard" {
		return nil, true
	}
	return heapTerm(r, e, read), false
}

// heapStoreOf is the heap store of a state; a state without one is refused,
// since entry puts one at every function's entry.
func heapStoreOf(r *jumpRun, s jumpState, at token.Pos) *HeapStore {
	h, ok := heapOf(s)
	if !ok {
		r.stop(unsupported(at, "heap: no heap store in this state"))
		return HeapEmpty(r.logic())
	}
	return h
}

// heapPut returns s with the heap store h.
func heapPut(s jumpState, h *HeapStore) jumpState {
	if s.stores == nil {
		s.stores = map[string]jumpStore{}
	}
	s.stores[heapLane] = h
	return s
}

// heapKnow adds facts to a state, as the abstraction lane's learn does.
func heapKnow(s jumpState, facts []*logic.Term) jumpState {
	for _, f := range facts {
		if f != nil {
			s = s.knowing(termBool(f))
		}
	}
	return s
}

// inhale gains amount of the cell(s) e addresses. value gives a cell's
// content; cell names the cells of one e apart and depends only on its
// type. For a location it is "". The goals of an inhale are recorded here.
func (heapCells) inhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, value func(cell string, sort *logic.Sort) *logic.Term) jumpState {
	loc, facts, ok := heapLocOf(r, e, read)
	if !ok {
		return s
	}
	h := heapStoreOf(r, s, e.Pos())
	a, err := HeapOfTerm(amount, e.Pos())
	if err != nil {
		r.stop(err)
		return s
	}
	var v *logic.Term
	if value != nil {
		v = value("", loc.Sort)
	}
	out, goals, more := h.Inhale(loc, a, v)
	s = heapPut(s, out)
	// The store's section 3 facts are added after every inhale: the store
	// returns none in HeapFacts, so without this held <= 1 is never known.
	s = heapKnow(s, append(append(append([]*logic.Term{}, facts...), more...), out.Facts(b)...))
	for _, g := range goals {
		if s, ok = r.check(s, termBool(g), failure("contract_not_well_formed", "negative_permission_error"), e.Pos()); !ok {
			return s
		}
	}
	return s
}

// exhale gives up amount of the cell(s) e addresses, and reports each
// content to keep. With small the amount is a wildcard's: the obligation is
// that something is held, and then that amount is less than what is held.
// A failure is failure(site, "permission_error"). Values are read in read.
func (heapCells) exhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, small bool, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool) {
	loc, facts, ok := heapLocOf(r, e, read)
	if !ok {
		return s, false
	}
	h := heapStoreOf(r, s, at)
	b := r.logic()
	why := failure(site, "permission_error")
	s = heapKnow(s, facts)
	if keep != nil {
		// The content is read in the state before the exhale, as Viper does.
		v, readFacts, held, _ := h.Read(loc)
		s = heapKnow(s, readFacts)
		if _, ok = r.check(s, termBool(held), why, at); !ok {
			return s, false
		}
		keep("", v)
	}
	if small {
		// 0 < amount ==> 0 < held, then amount < held is known.
		held := h.Held(loc).t
		something := b.Implies(b.Lt(heapZero(b), amount), b.Lt(heapZero(b), held))
		if s, ok = r.check(s, termBool(something), why, at); !ok {
			return s, false
		}
		// Take a wildcard part c with 0 < c < held: its goal 0 < held was just
		// recorded; its fact is assumed, never checked.
		hh := HeapAmount{t: held}
		part, goal, fact := HeapWildcardPart(b, hh)
		s = heapKnow(s, []*logic.Term{goal, fact})
		out, goals, more := h.Exhale(loc, part)
		s = heapPut(s, out)
		s = heapKnow(s, append(append([]*logic.Term{}, more...), out.Facts(b)...))
		for _, g := range goals {
			g := g
			if g == nil {
				continue
			}
			if s, ok = r.check(s, termBool(g), why, at); !ok {
				return s, false
			}
		}
		return s, r.err == nil
	}
	a, err := HeapOfTerm(amount, at)
	if err != nil {
		r.stop(err)
		return s, false
	}
	out, goals, more := h.Exhale(loc, a)
	s = heapPut(s, out)
	s = heapKnow(s, append(append([]*logic.Term{}, more...), out.Facts(b)...))
	for _, g := range goals {
		if _, ok = r.check(s, termBool(g), why, at); !ok {
			return s, false
		}
	}
	return s, r.err == nil
}
