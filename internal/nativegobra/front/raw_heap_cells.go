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
	"math/big"
	"strconv"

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
// A ghost pointer is a reference as any other: Gobra translates both kinds to
// one.
func heapLocOf(r *jumpRun, e ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	e = feUnparen(e)
	if x, ok := e.(*ast.UnaryExpr); ok && x.Op == token.AND {
		return heapAddressOf(r, x.X, s)
	}
	t := feTypeOf(r, e)
	if !feBad(feSingle(t)) {
		t = feUnder(feSingle(t))
	}
	if feBad(t) || !feIsPointer(t) {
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
		index := tyFieldIndex(base.Fields, v.Sel.Name)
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
	t := feSingle(feTypeOf(r, e))
	if feBad(t) {
		heapRefuse(r, e.Pos(), "%s was not checked", feExprStem(e))
		return HeapRef{}, nil, nil, false
	}
	switch u := feUnder(t); u.Kind {
	case "pointer", "gpointer":
		ref, err := HeapRefOf(heapTerm(r, e, s), pos(r, e.Pos()))
		if err != nil {
			r.stop(err)
		}
		return ref, nil, feUnder(u.Elem), r.err == nil
	case "struct", "array":
		loc, facts, ok := heapAddressOf(r, e, s)
		return loc.Ref, facts, u, ok
	default:
		heapRefuse(r, e.Pos(), "a field or an element of a %s", u.Kind)
	}
	return HeapRef{}, nil, nil, false
}

// heapElementOf is &a[i]. a is ALWAYS reduced to the array in memory: for a
// slice, elem(sarray(s), soffset(s) + i) with the array's bounds
// (INTEGRATION.md section 3). A slice value is a heapSlice with those terms.
func heapElementOf(r *jumpRun, v *ast.IndexExpr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	at := v.Pos()
	t := feSingle(feTypeOf(r, v.X))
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
		loc, facts, err := HeapSliceElement(r.logic(), sv.array, sv.offset, heapTerm(r, v.Index, s), heapAlen(r.logic(), sv.array), sv.elem, pos(r, at))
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
// pointer is Ref, a slice is Slice, and a string has the sort of the types
// lane. A struct or an array in memory is no cell: its location gets
// heapPlaceSort, which is good for an address and which heapCell refuses for
// everything else.
func heapElemSort(r *jumpRun, t *feType, at token.Pos) *logic.Sort {
	if t = feSingle(t); feBad(t) {
		heapRefuse(r, at, "a cell of a type that was not checked")
		return logic.IntSort()
	}
	u := feUnder(t)
	switch {
	case feIsPointer(u):
		return heapRefSort()
	case u.Kind == "array", u.Kind == "struct":
		return heapPlaceSort()
	case u.Kind == "slice", u.Kind == "ghostslice":
		return heapSliceSort()
	case u.Kind == "string":
		return tyStringSort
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

// heapCell reports whether loc is one cell of the store. heapLeaves asks it
// of whatever it takes for a cell, and everything that works on the store goes
// through heapLeaves. A struct or an array in memory is no cell: as one
// opaque chunk at p, acc(p) of a *struct{} would prove p != nil, and acc(p)
// would give nothing at p.x, so that `refute acc(&p.x)` is proved
// (PROOFS2.md, P1 and P2). It is false too when the location was refused.
func heapCell(r *jumpRun, loc HeapLoc, at token.Position) bool {
	if r.err == nil && loc.Sort.Equal(heapPlaceSort()) {
		r.stop(unsupported(at, "heap: a struct or an array in memory is its fields or elements, not one cell"))
	}
	return r.err == nil
}

// heapLeaf is one cell of a place. path tells the cells of one place apart,
// "" for a place that is a cell itself, and depends only on the type.
type heapLeaf struct {
	loc  HeapLoc
	path string
}

// heapLeaves are the cells of the place loc of type t, with the facts of
// their references. A struct in memory is its fields, in order, and an array
// its elements, down to those that are cells
// (SharedStructComponent.scala:60-69, ArrayEncoding.scala); so acc(p) of a
// struct is acc of every one of them, and nothing is ever held at p itself.
// An array of length 0 has no cells, and acc of it says nothing, as in Gobra.
// A struct without fields is refused by heapCell (INTEGRATION.md section 3).
func heapLeaves(r *jumpRun, loc HeapLoc, t *feType, path string, at token.Pos) ([]heapLeaf, []*logic.Term, bool) {
	b, u := r.logic(), feUnder(t)
	var leaves []heapLeaf
	var facts []*logic.Term
	below := func(part HeapLoc, more []*logic.Term, typ *feType, path string) bool {
		in, inner, ok := heapLeaves(r, part, typ, path, at)
		leaves, facts = append(leaves, in...), append(append(facts, more...), inner...)
		if ok && len(leaves) > heapMaxCells {
			heapRefuse(r, at, "a place of more than %d cells", heapMaxCells)
		}
		return ok && r.err == nil
	}
	switch {
	case u.Kind == "struct" && len(u.Fields) != 0:
		for i, f := range u.Fields {
			field, more := HeapField(b, loc.Ref, i, heapElemSort(r, f.Type, at))
			if !below(field, more, f.Type, path+"."+strconv.Itoa(i)) {
				return nil, nil, false
			}
		}
	case u.Kind == "array" && u.Len != nil:
		if u.Len.Cmp(big.NewInt(heapMaxCells)) > 0 {
			heapRefuse(r, at, "an array of more than %d elements", heapMaxCells)
			return nil, nil, false
		}
		facts = heapArrayFacts(b, loc.Ref, u.Len)
		for i := range u.Len.Int64() {
			cell, more, err := HeapElement(b, loc.Ref, b.Int(i), b.BigInt(u.Len), heapElemSort(r, u.Elem, at), pos(r, at))
			if err != nil {
				r.stop(err)
				return nil, nil, false
			}
			if !below(cell, more, u.Elem, heapIndexPath(path, i)) {
				return nil, nil, false
			}
		}
	default:
		return []heapLeaf{{loc: loc, path: path}}, nil, heapCell(r, loc, pos(r, at))
	}
	return leaves, facts, r.err == nil
}

// heapLeavesOf are the cells that acc(e) is about: those of the place that
// heapLocOf names.
func heapLeavesOf(r *jumpRun, e ast.Expr, s jumpState) ([]heapLeaf, []*logic.Term, bool) {
	loc, facts, ok := heapLocOf(r, e, s)
	if !ok {
		return nil, nil, false
	}
	var t *feType
	if x, is := feUnparen(e).(*ast.UnaryExpr); is && x.Op == token.AND {
		t = feTypeOf(r, x.X)
	} else {
		t = feUnder(feSingle(feTypeOf(r, e))).Elem // heapLocOf has seen that it is a pointer
	}
	if feBad(t) {
		heapRefuse(r, e.Pos(), "acc of a place whose type was not checked")
		return nil, nil, false
	}
	leaves, more, ok := heapLeaves(r, loc, t, "", e.Pos())
	return leaves, append(facts, more...), ok
}

// heapSlice is a slice value: its term, and its parts (raw_heap_slice.go). It
// is a jumpValue, so it can sit in jumpState.values.
type heapSlice struct {
	t        *logic.Term // of heapSliceSort
	array    HeapRef
	offset   *logic.Term
	length   *logic.Term
	capacity *logic.Term
	elem     *logic.Sort // the sort of the slice's ELEMENT: the sort of its cells
}

func (v heapSlice) key() string { return "slice(" + v.t.Key() + "," + v.elem.String() + ")" }

func (v heapSlice) term(r *jumpRun) *logic.Term { return v.t }

// fresh is an arbitrary slice of the same type at a loop head. Keeping the
// old value would leave a slice that a loop assigns unchanged at the head: a
// false proof.
func (v heapSlice) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, heapSliceOf(r, r.logic().Fresh("heap:slice", heapSliceSort()), v.elem))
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

// inhale gains amount of each cell of e. value gives a cell's content. The
// goal of an inhale is recorded here: 0 <= amount.
func (heapCells) inhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, value func(cell string, sort *logic.Sort) *logic.Term) jumpState {
	at := pos(r, e.Pos())
	leaves, facts, ok := heapLeavesOf(r, e, read)
	if !ok {
		return s
	}
	a, err := HeapOfTerm(amount, at)
	if err != nil {
		r.stop(err)
		return s
	}
	s = heapKnow(s, facts)
	for _, c := range leaves {
		var v *logic.Term
		if value != nil {
			v = value(c.path, c.loc.Sort)
		}
		s = heapGain(r, s, c.loc, a, v, at)
	}
	return heapSettled(r, s, at)
}

// heapGain inhales one cell and records 0 <= amount. The caller says
// heapSettled after the last cell.
func heapGain(r *jumpRun, s jumpState, loc HeapLoc, a HeapAmount, v *logic.Term, at token.Position) jumpState {
	out, goals, more := heapStoreOf(r, s, at).Inhale(loc, a, v)
	return heapGained(r, heapKnow(heapPut(s, out), more), at, goals)
}

// heapTake exhales one cell and records its goals. The caller says
// heapSettled after the last cell.
func heapTake(r *jumpRun, s jumpState, loc HeapLoc, a HeapAmount, site string, at token.Position) (jumpState, bool) {
	out, goals, more := heapStoreOf(r, s, at).Exhale(loc, a)
	s, ok := heapTaken(r, heapKnow(heapPut(s, out), more), site, at, goals)
	return s, ok && r.err == nil
}

// heapSettled assumes the section 3 facts of the store, which it returns
// nowhere else: without them held <= 1 is never known. It comes once, AFTER
// all goals of an operation were recorded. held <= 1 for amounts that are not
// yet known to be non-negative admits a negative one, and 0 <= amount is
// itself a goal (the abstraction lane, on a44a781).
func heapSettled(r *jumpRun, s jumpState, at token.Position) jumpState {
	return heapKnow(s, heapStoreOf(r, s, at).Facts(r.logic()))
}

// exhale gives up amount of each cell of e, and reports the contents to
// keep. Values are read in read, before anything is taken. With small the
// amount is a wildcard's. A failure is failure(site, "permission_error").
func (heapCells) exhale(r *jumpRun, e ast.Expr, read, s jumpState, amount *logic.Term, small bool, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool) {
	leaves, facts, ok := heapLeavesOf(r, e, read)
	if !ok {
		return s, false
	}
	a, err := HeapOfTerm(amount, at)
	if err != nil {
		r.stop(err)
		return s, false
	}
	s = heapKnow(s, facts)
	for _, c := range leaves {
		if small {
			s, ok = heapExhaleSmall(r, c, a, s, site, at, keep)
		} else {
			// The content is read and reported to keep. The read's own goal,
			// 0 < held, is NOT assumed here: as a fact it folds to false when
			// nothing is held, and false proves the demand (the abstraction
			// lane found this on fe079d0: foldWithoutThePermission was
			// proved). The Exhale goals imply 0 < held wherever amount > 0,
			// and they are checked. With an amount of 0 nothing is required,
			// so `x != nil ==> acc(x)` holds for a nil x.
			s = heapKeep(r, s, c, at, keep)
			s, ok = heapTake(r, s, c.loc, a, site, at)
		}
		if !ok {
			return s, false
		}
	}
	return heapSettled(r, s, at), r.err == nil
}

// heapKeep reports the content of a cell to keep. The facts of the read say
// only what the value is where something is held, and may be assumed.
func heapKeep(r *jumpRun, s jumpState, c heapLeaf, at token.Position, keep func(cell string, value *logic.Term)) jumpState {
	if keep == nil {
		return s
	}
	v, facts, _, _ := heapStoreOf(r, s, at).Read(c.loc)
	keep(c.path, v)
	return heapKnow(s, facts)
}

// heapExhaleSmall is exhale for a wildcard's amount. The abstraction lane's
// amount is used as it stands, NOT a part of HeapWildcardPart: the goal is
// 0 < amount ==> 0 < held, and the fact assumed is 0 < amount ==>
// amount < held. Assuming 0 < held outright would be a contradiction when
// a condition makes the amount 0, and prove anything (finding 2).
func heapExhaleSmall(r *jumpRun, c heapLeaf, a HeapAmount, s jumpState, site string, at token.Position, keep func(cell string, value *logic.Term)) (jumpState, bool) {
	b := r.logic()
	positive := b.Lt(heapZero(b), a.t)
	held := heapStoreOf(r, s, at).Held(c.loc).t
	goal := b.Implies(positive, b.Lt(heapZero(b), held))
	s, ok := heapCheck(r, s, failure(site, "permission_error"), at, goal)
	if !ok {
		return s, false
	}
	// Now, and only now, 0 < amount ==> 0 < held is known on the path: the
	// goal was checked. So the content may be read and reported to keep; a
	// wildcard fold that forgot its values could only cost proofs.
	s = heapKeep(r, s, c, at, keep)
	s = heapKnow(s, []*logic.Term{b.Implies(positive, b.Lt(a.t, held))})
	return heapTake(r, s, c.loc, a, site, at)
}

// held is the condition that s holds amount of each cell of e. It moves
// nothing; assume needs it. A wildcard asks only that something is held.
func (heapCells) held(r *jumpRun, e ast.Expr, s jumpState, amount *logic.Term) *logic.Term {
	b, at := r.logic(), pos(r, e.Pos())
	leaves, facts, ok := heapLeavesOf(r, e, s)
	if !ok {
		return b.False()
	}
	h := heapStoreOf(r, s, at)
	cond := b.True()
	for _, c := range leaves {
		held := h.Held(c.loc).t
		if amount == nil {
			cond = b.And(cond, b.Lt(heapZero(b), held))
			continue
		}
		a, err := HeapOfTerm(amount, at)
		if err != nil {
			r.stop(err)
			return b.False()
		}
		cond = b.And(cond, b.Le(a.t, held))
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
	elem, _, err := HeapSliceElement(b, v.array, v.offset, i, heapAlen(b, v.array), v.elem, token.Position{})
	if err != nil {
		return nil
	}
	inRange := b.And(b.Le(b.Int(0), i), b.Lt(i, v.length))
	return b.Forall([]*logic.Term{i}, nil, b.Implies(inRange, b.Lt(heapZero(b), h.Held(elem).t)))
}
