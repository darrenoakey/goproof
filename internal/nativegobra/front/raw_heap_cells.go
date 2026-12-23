package front

// Heap's cells for the abstraction lane: absCells, declared in
// raw_abs_fold.go and requested in abstraction/REQUESTS.md section 1. The
// abstraction lane multiplies the amounts and keeps predicate instances in
// its own store, "abs"; this file is only the locations: acc of a pointer,
// a field, an element. docs/parity-lanes/heap/RESOURCES.md sections 2 to 5.
// Read by the abstraction lane at 062e7c3; its findings are fixed here.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapCells is absCells. The abstraction lane owns the variable: it sets
// absLocations = heapCells{} in ITS init, since absLocations is declared in
// its raw_abs_lower.go and this branch does not declare it.
type heapCells struct{}

// pos is the token.Position of a token.Pos, through the run's file set.
// unsupported, HeapRefOf, HeapOfTerm and HeapElement take a token.Position;
// a token.Pos does not compile there.
func pos(r *jumpRun, p token.Pos) token.Position { return r.at(p) }

// heapRefuse stops the run with a heap message at p.
func heapRefuse(r *jumpRun, p token.Pos, format string, args ...any) {
	r.stop(unsupported(pos(r, p), "heap: "+format, args...))
}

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
	heapRefuse(r, e.Pos(), "%s has no value this lane can read as a term", feExprStem(e))
	return r.logic().Fresh("heap:none", logic.IntSort())
}

// heapLocOf is the location a target names, with the facts of its reference
// term. A target is what acc's first argument addresses, after access()
// split it: &x.f, &*p, &a[i], or a pointer p itself (acc(p) is acc(&*p)).
// It refuses ghost pointers, which are not heap references.
func heapLocOf(r *jumpRun, e ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	e = feUnparen(e)
	if x, ok := e.(*ast.UnaryExpr); ok && x.Op == token.AND {
		return heapAddressOf(r, x.X, s)
	}
	t := feTypeOf(r, e)
	if feBad(t) || !feIsPointer(t) || t.Kind == "gpointer" {
		heapRefuse(r, e.Pos(), "acc of %s, which is not a pointer", feExprStem(e))
		return HeapLoc{}, nil, false
	}
	ref, err := HeapRefOf(heapTerm(r, e, s), pos(r, e.Pos()))
	if err != nil {
		r.stop(err)
		return HeapLoc{}, nil, false
	}
	return HeapLoc{Ref: ref, Sort: heapElemSort(r, t.Elem, e.Pos())}, nil, true
}

// heapAddressOf is the place that x names, for &x and for a read of x or a
// store to it: *p, a field, an element, or a variable declared with @. A
// path such as p.inner.f or x.a[i] goes through the reference of each step,
// as in Gobra's encoding of an address. A variable that is not declared
// with @ is refused: it has no reference.
func heapAddressOf(r *jumpRun, x ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	x = feUnparen(x)
	at := x.Pos()
	switch v := x.(type) {
	case *ast.Ident: // &x, x declared with @
		return heapVariable(r, v, s)
	case *ast.StarExpr: // &*p is p
		return heapLocOf(r, v.X, s)
	case *ast.SelectorExpr: // &p.f and &x.f
		ref, facts, base, ok := heapBase(r, v.X, s)
		if !ok {
			return HeapLoc{}, nil, false
		}
		if base.Kind != "struct" {
			heapRefuse(r, at, "a field of a %s", base.Kind)
			return HeapLoc{}, nil, false
		}
		index := fieldIndex(base.Fields, v.Sel.Name)
		if index < 0 { // promoted from an embedded one, or a method
			heapRefuse(r, at, "%s is not a field of the struct itself", v.Sel.Name)
			return HeapLoc{}, nil, false
		}
		loc, more := HeapField(r.logic(), ref, index, heapElemSort(r, base.Fields[index].Type, at))
		return loc, append(facts, more...), r.err == nil
	case *ast.IndexExpr: // &a[i], a an array in memory or a slice
		return heapElementOf(r, v, s)
	}
	heapRefuse(r, at, "& of %s, which is not a heap location", feExprStem(x))
	return HeapLoc{}, nil, false
}

// heapVariable is the place of a variable declared with @. The executor's
// variable of that name holds the reference (Declares), and it is read from
// the state itself: r.value of the name is mem:name, which reads the cell.
func heapVariable(r *jumpRun, id *ast.Ident, s jumpState) (HeapLoc, []*logic.Term, bool) {
	l, ok := r.lowering.(feLowered)
	if !ok || l.c.memory(id) == "" {
		heapRefuse(r, id.Pos(), "%s is not declared with @ and has no reference", id.Name)
		return HeapLoc{}, nil, false
	}
	p, ok := s.values[id.Name].(heapPointer)
	if !ok {
		heapRefuse(r, id.Pos(), "%s is declared with @ and holds no reference here", id.Name)
		return HeapLoc{}, nil, false
	}
	loc := HeapLoc{Ref: p.ref, Sort: heapElemSort(r, feTypeOf(r, id), id.Pos())}
	return loc, nil, r.err == nil
}

// heapBase is what a field or an element is taken of: the reference of the
// struct or array, the facts of that reference, and its type. e is a pointer
// to it, whose value is the reference, or the place itself.
func heapBase(r *jumpRun, e ast.Expr, s jumpState) (HeapRef, []*logic.Term, *feType, bool) {
	t := feTypeOf(r, e)
	if feBad(t) {
		heapRefuse(r, e.Pos(), "%s was not checked", feExprStem(e))
		return HeapRef{}, nil, nil, false
	}
	switch u := feUnder(t); u.Kind {
	case "pointer":
		ref, err := HeapRefOf(heapTerm(r, e, s), pos(r, e.Pos()))
		if err != nil {
			r.stop(err)
		}
		return ref, nil, feUnder(u.Elem), r.err == nil
	case "struct", "array":
		loc, facts, ok := heapAddressOf(r, e, s)
		return loc.Ref, facts, u, ok
	default: // a ghost pointer is no heap reference
		heapRefuse(r, e.Pos(), "a field or an element of a %s", u.Kind)
	}
	return HeapRef{}, nil, nil, false
}

// heapElementOf is &a[i]. a is ALWAYS reduced to the array in memory: for a
// slice, elem(sarray(s), soffset(s) + i) with the array's bounds
// (INTEGRATION.md section 3). A slice value is a heapSlice with those terms.
func heapElementOf(r *jumpRun, v *ast.IndexExpr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	at := v.Pos()
	t := feTypeOf(r, v.X)
	if feBad(t) {
		heapRefuse(r, at, "an element of %s, which was not checked", feExprStem(v.X))
		return HeapLoc{}, nil, false
	}
	if u := feUnder(t); u.Kind == "slice" || u.Kind == "ghostslice" {
		sv, ok := r.value(v.X, s).(heapSlice)
		if !ok {
			heapRefuse(r, at, "a slice value this lane did not make")
			return HeapLoc{}, nil, false
		}
		loc, facts, err := HeapSliceElement(r.logic(), sv.array, sv.offset, heapTerm(r, v.Index, s), sv.length, heapElemSort(r, u.Elem, at), pos(r, at))
		if err != nil {
			r.stop(err)
		}
		return loc, facts, r.err == nil
	}
	ref, facts, base, ok := heapBase(r, v.X, s)
	if !ok {
		return HeapLoc{}, nil, false
	}
	if base.Kind != "array" || base.Len == nil {
		heapRefuse(r, at, "an element of a %s without a known length", base.Kind)
		return HeapLoc{}, nil, false
	}
	b := r.logic()
	loc, more, err := HeapElement(b, ref, heapTerm(r, v.Index, s), b.BigInt(base.Len), heapElemSort(r, base.Elem, at), pos(r, at))
	if err != nil {
		r.stop(err)
	}
	return loc, append(facts, more...), r.err == nil
}

// heapElemSort is the sort of a cell's value. Scalars are Int and Bool, a
// pointer is Ref, and a slice is carried as a value and never stored in a
// cell in this slice. A struct or an array in memory is no cell: its
// location gets heapPlaceSort, which is good for an address and which
// heapCell refuses for everything else.
func heapElemSort(r *jumpRun, t *feType, at token.Pos) *logic.Sort {
	if feBad(t) {
		heapRefuse(r, at, "a cell of a type that was not checked")
		return logic.IntSort()
	}
	u := feUnder(t)
	switch {
	case feIsPointer(t):
		return heapRefSort()
	case u.Kind == "array", u.Kind == "struct":
		return heapPlaceSort()
	case u.Kind == "slice", u.Kind == "ghostslice":
		heapRefuse(r, at, "a slice stored in a cell is not in this slice")
		return logic.IntSort()
	}
	switch feScalar(t) {
	case "int":
		return logic.IntSort()
	case "bool":
		return logic.BoolSort()
	}
	heapRefuse(r, at, "a cell of type %s is not in this slice", t)
	return logic.IntSort()
}

// heapCell reports whether loc is one cell of the store. Inhale, exhale,
// held, read, write and every allocation ask it before they touch the
// store. A struct or an array in memory is refused until these run over its
// fields or elements: as one opaque chunk at p, acc(p) of a *struct{} would
// prove p != nil, and acc(p) would give nothing at p.x, so that
// `refute acc(&p.x)` is proved (PROOFS2.md, P1 and P2). It is false too
// when the location itself was refused.
func heapCell(r *jumpRun, loc HeapLoc, at token.Position) bool {
	if r.err == nil && loc.Sort.Equal(heapPlaceSort()) {
		r.stop(unsupported(at, "heap: a struct or an array in memory is its fields or elements, not one cell"))
	}
	return r.err == nil
}

// heapSlice is a slice value: the array it is a view of, the offset and the
// length. It is a jumpValue, so it can sit in jumpState.values.
type heapSlice struct {
	array  HeapRef
	offset *logic.Term
	length *logic.Term
	elem   *logic.Sort // the sort of the slice's ELEMENT: the sort of its cells
}

func (v heapSlice) key() string {
	return "slice(" + v.array.t.Key() + "," + v.offset.Key() + "," + v.length.Key() + "," + v.elem.String() + ")"
}

// fresh is an arbitrary slice of the same type at a loop head: a fresh
// array, offset and length, with 0 <= offset, 0 <= length and, only under
// 0 < length, a non-nil array. A nil slice has the default array, offset,
// length and cap 0 (SliceEncoding.scala:709-722), so "the array is not nil"
// on its own is not true in every execution for a slice a loop may set to
// nil (the abstraction lane, on fe079d0). Keeping the old value would leave
// a slice that a loop assigns unchanged at the head: a false proof.
func (v heapSlice) fresh(r *jumpRun, name string, s jumpState) jumpState {
	b := r.logic()
	arr := b.Fresh("heap:array", heapRefSort())
	off := b.Fresh("heap:offset", logic.IntSort())
	ln := b.Fresh("heap:length", logic.IntSort())
	s = s.knowing(termBool(b.Le(b.Int(0), off)))
	s = s.knowing(termBool(b.Le(b.Int(0), ln)))
	s = s.knowing(termBool(b.Implies(b.Lt(b.Int(0), ln), b.Not(b.Eq(arr, HeapNilRef(b).t)))))
	return s.with(name, heapSlice{array: HeapRef{t: arr}, offset: off, length: ln, elem: v.elem})
}

// heapPointer is a pointer value: its reference term. It is a jumpValue.
type heapPointer struct {
	ref HeapRef
}

func (v heapPointer) key() string { return "ptr(" + v.ref.t.Key() + ")" }

// fresh is an arbitrary pointer of the same type at a loop head: a fresh
// reference. Keeping the old value would leave a pointer that a loop
// assigns unchanged at the head: a false proof (finding 3).
func (v heapPointer) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, heapPointer{ref: HeapRef{t: r.logic().Fresh("heap:pointer", heapRefSort())}})
}

func (v heapPointer) term(r *jumpRun) *logic.Term { return v.ref.t }

// amount reads a permission amount, as absCells asks. An amount is a
// RatSort term; a wildcard is wild == true with t nil.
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
func heapStoreOf(r *jumpRun, s jumpState, at token.Position) *HeapStore {
	h, ok := heapOf(s)
	if !ok {
		r.stop(unsupported(at, "heap: no heap store in this state"))
		return HeapEmpty(r.logic())
	}
	return h
}

// heapPut returns s with the heap store h. The stores map is COPIED first:
// a state is never changed in place, since the exhale of an assert or a
// refute must leave the state that goes on untouched (finding 1).
func heapPut(s jumpState, h *HeapStore) jumpState {
	stores := make(map[string]jumpStore, len(s.stores)+1)
	for lane, store := range s.stores {
		stores[lane] = store
	}
	stores[heapLane] = h
	s.stores = stores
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

// heapCheck records each goal in order under why; false ends the path.
func heapCheck(r *jumpRun, s jumpState, why string, at token.Position, goals ...*logic.Term) (jumpState, bool) {
	var ok bool
	for _, g := range goals {
		if g == nil {
			continue
		}
		if s, ok = r.check(s, termBool(g), why, at); !ok {
			return s, false
		}
	}
	return s, true
}

// heapTaken records the goals of an Exhale in order. The first is
// 0 <= amount, for which Gobra has a reason of its own
// (DefaultErrorBackTranslator.scala:73); the others are what must be held.
func heapTaken(r *jumpRun, s jumpState, site string, at token.Position, goals Goals) (jumpState, bool) {
	s, ok := heapCheck(r, s, failure(site, "negative_permission_error"), at, goals[0])
	if !ok {
		return s, false
	}
	return heapCheck(r, s, failure(site, "permission_error"), at, goals[1:]...)
}

// heapGained records the goals of an Inhale, 0 <= amount. The site is
// r.site: that of the contract, the invariant or the predicate the acc is
// in (PROOFS2.md, P5). An amount that is a numeral has nothing to record.
func heapGained(r *jumpRun, s jumpState, at token.Position, goals Goals) jumpState {
	for _, g := range goals {
		if g.Op() == logic.OpTrue {
			continue
		}
		var ok bool
		if s, ok = r.defined(s, termBool(g), "negative_permission_error", at); !ok {
			return s
		}
	}
	return s
}

// inhale gains amount of the cell e addresses. value gives the cell's
// content; cell names the cells of one e apart and depends only on its type
// ("" for a location). The goal of an inhale is recorded here: 0 <= amount.
func (heapCells) inhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, value func(cell string, sort *logic.Sort) *logic.Term) jumpState {
	loc, facts, ok := heapLocOf(r, e, read)
	if !ok || !heapCell(r, loc, pos(r, e.Pos())) {
		return s
	}
	b := r.logic()
	h := heapStoreOf(r, s, pos(r, e.Pos()))
	a, err := HeapOfTerm(amount, pos(r, e.Pos()))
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
	s = heapKnow(s, append(append([]*logic.Term{}, facts...), more...))
	// 0 <= amount first, then the store's section 3 facts, which the store
	// returns nowhere else: without them held <= 1 is never known.
	s = heapGained(r, s, pos(r, e.Pos()), goals)
	return heapKnow(s, out.Facts(b))
}

// exhale gives up amount of the cell e addresses, and reports the content
// to keep. Values are read in read, before anything is taken. With small
// the amount is a wildcard's. A failure is failure(site, "permission_error").
func (heapCells) exhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, small bool, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool) {
	loc, facts, ok := heapLocOf(r, e, read)
	if !ok || !heapCell(r, loc, at) {
		return s, false
	}
	b := r.logic()
	h := heapStoreOf(r, s, at)
	s = heapKnow(s, facts)
	if small {
		return heapExhaleSmall(r, h, loc, amount, s, site, at, keep)
	}
	a, err := HeapOfTerm(amount, at)
	if err != nil {
		r.stop(err)
		return s, false
	}
	if keep != nil {
		// The content is read and reported to keep. The read's own goal,
		// 0 < held, is NOT assumed here: as a fact it folds to false when
		// nothing is held, and false proves the demand (the abstraction lane
		// found this on fe079d0: foldWithoutThePermission was proved). The
		// Exhale goals below imply 0 < held wherever amount > 0, and they are
		// checked. With an amount of 0 nothing is required, so `x != nil ==>
		// acc(x)` holds for a nil x. readFacts say only what v is where
		// something is held, and may be assumed.
		v, readFacts, _, _ := h.Read(loc)
		s = heapKnow(s, readFacts)
		keep("", v)
	}
	// The goals are checked BEFORE the store's facts are assumed. out.Facts
	// has held <= 1 for the after-amounts; assumed first, with 0 <= p not yet
	// known it admits a negative p, and 0 <= p is itself one of the goals
	// (the abstraction lane, on a44a781). The facts hold on the path once
	// the amounts are known non-negative.
	out, goals, more := h.Exhale(loc, a)
	s = heapPut(s, out)
	s = heapKnow(s, more)
	s, ok = heapTaken(r, s, site, at, goals)
	if !ok {
		return s, false
	}
	return heapKnow(s, out.Facts(b)), r.err == nil
}

// heapExhaleSmall is exhale for a wildcard's amount. The abstraction lane's
// amount is used as it stands, NOT a part of HeapWildcardPart: the goal is
// 0 < amount ==> 0 < held, and the fact assumed is 0 < amount ==>
// amount < held. Assuming 0 < held outright would be a contradiction when
// a condition makes the amount 0, and prove anything (finding 2).
func heapExhaleSmall(r *jumpRun, h *HeapStore, loc HeapLoc, amount *logic.Term, s jumpState, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool) {
	b := r.logic()
	positive := b.Lt(heapZero(b), amount)
	held := h.Held(loc).t
	goal := b.Implies(positive, b.Lt(heapZero(b), held))
	s, ok := heapCheck(r, s, failure(site, "permission_error"), at, goal)
	if !ok {
		return s, false
	}
	// Now, and only now, 0 < amount ==> 0 < held is known on the path: the
	// goal was checked. So the content may be read and reported to keep; a
	// wildcard fold that forgot its values could only cost proofs.
	if keep != nil {
		v, readFacts, _, _ := h.Read(loc)
		s = heapKnow(s, readFacts)
		keep("", v)
	}
	s = heapKnow(s, []*logic.Term{b.Implies(positive, b.Lt(amount, h.Held(loc).t))})
	a, err := HeapOfTerm(amount, at)
	if err != nil {
		r.stop(err)
		return s, false
	}
	out, goals, more := h.Exhale(loc, a)
	s = heapPut(s, out)
	s = heapKnow(s, more)
	s, ok = heapTaken(r, s, site, at, goals)
	if !ok {
		return s, false
	}
	return heapKnow(s, out.Facts(b)), r.err == nil
}

// held is the condition that s holds amount of the cell e addresses. It
// moves nothing; assume needs it. A wildcard asks only that something is
// held.
func (heapCells) held(r *jumpRun, e ast.Expr, s jumpState, amount *logic.Term) *logic.Term {
	loc, facts, ok := heapLocOf(r, e, s)
	if !ok || !heapCell(r, loc, pos(r, e.Pos())) {
		return r.logic().False()
	}
	b := r.logic()
	h := heapStoreOf(r, s, pos(r, e.Pos()))
	heldTerm := h.Held(loc).t
	var cond *logic.Term
	if amount == nil {
		cond = b.Lt(heapZero(b), heldTerm)
	} else {
		a, err := HeapOfTerm(amount, pos(r, e.Pos()))
		if err != nil {
			r.stop(err)
			return b.False()
		}
		cond = b.Le(a.t, heldTerm)
	}
	for _, f := range facts {
		cond = b.And(cond, f)
	}
	return cond
}

// sliceReadable is the condition that some positive amount is held to every
// cell of the slice v within v.length, as ONE term:
//
//	forall i :: 0 <= i && i < length ==> 0 < held(elem(array, offset + i))
//
// held is the store's sum over its chunks by term equality, so this holds
// for acc(s) of a whole slice and for a quantified forall i :: ... ==> acc(&s[i])
// alike, whichever way the permission was inhaled. It moves nothing. nil
// when the store cannot say: no store in s, or no heap slice value. The
// caller records it as the precondition of a conversion (load_error:
// permission_error, slices/slice-to-seq-fail1). Collections' CONVERT.md asks
// for it.
func sliceReadable(r *jumpRun, s jumpState, v heapSlice) *logic.Term {
	h, ok := heapOf(s)
	if !ok {
		return nil
	}
	b := r.logic()
	i := b.Var("heap:i", logic.IntSort())
	// The cell's sort is the ELEMENT's, which the slice value carries; the
	// length's sort is Int and would make every []bool or []*T cell a
	// stranger to its own chunks, so held would sum to 0.
	if v.elem == nil || v.elem.Equal(heapPlaceSort()) {
		return nil
	}
	elem, _, err := HeapSliceElement(b, v.array, v.offset, i, v.length, v.elem, token.Position{})
	if err != nil {
		return nil
	}
	inRange := b.And(b.Le(b.Int(0), i), b.Lt(i, v.length))
	return b.Forall([]*logic.Term{i}, nil, b.Implies(inRange, b.Lt(heapZero(b), h.Held(elem).t)))
}
