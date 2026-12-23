package front

// Heap's lowering through the shared registry: the value of a pointer, a
// read of a cell, new(T), and acc in a clause; a store through a location.
// docs/parity-lanes/heap/RESOURCES.md sections 3, 4, 5 and 11.
// Three hooks make it possible (native-parity-next, 717a940): r.define attaches
// facts to a fresh constant and they join every query that mentions it;
// r.always holds facts true in every execution; and an assignment whose left
// side is not a name is offered to Stmts under assignKeys.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapRegister is called from init. The TYPING of these keys is the types
// lane's, in feAddTyping; this is their lowering, in feLowerings, a
// separate map. form:acc:pred is the abstraction lane's and is not claimed.
func heapRegister() {
	feAddLowering("heap", feLowering{
		Entry:    heapEntry,
		Declares: heapDeclare,
		Values: map[string]func(r *jumpRun, e ast.Expr, s jumpState) any{
			// &x for a dereference, a field or an element: a pointer value.
			"un:&": heapAddressValue,
			// *p, p.f, a[i]: a read of a cell.
			"un:*":           heapReadValue,
			"sel:pointer":    heapReadValue,
			"sel:gpointer":   heapReadValue,
			"index:pointer":  heapReadValue,
			"index:gpointer": heapReadValue,
			"index:slice":    heapReadValue,
			// x, x.f and x[i] for x declared with @, and the address of one: the
			// place starts at the reference that the executor holds under the
			// name (raw_heap_shared.go).
			"mem:name":  heapReadValue,
			"mem:sel":   heapReadValue,
			"mem:index": heapReadValue,
			"un:&:mem":  heapAddressValue,
			// Slices (raw_heap_slice.go).
			"call:len:slice":      heapLenCap,
			"call:cap:slice":      heapLenCap,
			"call:len:ghostslice": heapLenCap,
			"call:cap:ghostslice": heapLenCap,
			"call:len:pointer":    heapLenCap,
			"call:len:gpointer":   heapLenCap,
			"call:cap:pointer":    heapLenCap,
			"call:cap:gpointer":   heapLenCap,
			"slice:slice":         heapSliceExpr,
			"slice:ghostslice":    heapSliceExpr,
			"slice:pointer":       heapSliceExpr,
			"slice:gpointer":      heapSliceExpr,
			"slice:array":         heapSliceExpr,
			"bin:==:slice":        heapSliceEq,
			"bin:!=:slice":        heapSliceEq,
			"index:ghostslice":    heapReadValue,
			// p == q and p != q: equality of two references. Gobra's encoding is
			// EqCmp of the two Ref terms (PointerEncoding.scala); a nil on either
			// side is the nil reference. KEYS.md: 45 and 32 files.
			"bin:==:pointer":  heapPointerEq,
			"bin:==:gpointer": heapPointerEq,
			"bin:!=:pointer":  heapPointerEq,
			"bin:!=:gpointer": heapPointerEq,
			// NOT bin:==:nil. nil has a kind of its own, so `nil == x` is keyed
			// by nil, and KEYS.md gives that key to heap by its default rule;
			// but the corpus has exactly one `nil ==`, and it is `nil == m`
			// for a map (issues/000893, which needs gomap besides). A Values
			// handler cannot decline, so claiming the key would refuse that
			// file with a heap message. `p == nil` and `p != nil` are keyed by
			// the pointer and are heap's.
		},
		// Allocations, which make cells: a Makes handler returns the state it
		// inhaled into, and makeStatement hands that state on (frontend
		// c108717). The same key inside an expression stops the run there,
		// so nothing is lost; the flow lane lifts new(T) and &T{..} into a
		// tmp := ... in Go's order, as for calls. r.site is assignment_error.
		Makes: map[string]func(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState){
			// new(T): a fresh cell with the zero of T, owned in full.
			"call:new": heapNewValue,
			// &T{..}: a fresh struct with every field owned in full. The stem of
			// a literal under & is un:&lit (frontend 7d892b4): "&T{..} makes
			// memory, &x does not". l.keys gives un:&lit:struct, then un:&lit.
			//
			// NEVER a key un:& or un:&:KIND here. For &x of a struct VARIABLE,
			// l.keys gives un:&:struct first, and a Makes entry under it would
			// send &x to heapNewStruct: a fresh cell where the program means
			// the address of an existing variable, and structs-simple1 wrong.
			// un:& in VALUES is the reference of an existing cell, as before.
			"un:&lit:struct": heapNewStruct,
			"un:&lit:array":  heapNewStruct,
			// make and []T{..}, up to heapMaxCells elements.
			"call:make:slice":      heapMakeSlice,
			"lit:slice":            heapSliceLit,
			"call:make:ghostslice": heapMakeSlice,
			"lit:ghostslice":       heapSliceLit,
		},
		// A store through a location. assignKeys gives "assign:" + each key of
		// the left side; := and several values stay with the core.
		Stmts: map[string]func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)){
			"assign:un:*":             heapStoreStmt,
			"assign:sel:pointer":      heapStoreStmt,
			"assign:sel:gpointer":     heapStoreStmt,
			"assign:index:pointer":    heapStoreStmt,
			"assign:index:gpointer":   heapStoreStmt,
			"assign:index:slice":      heapStoreStmt,
			"assign:index:ghostslice": heapStoreStmt,
			"assign:mem:name":         heapStoreStmt,
			"assign:mem:sel":          heapStoreStmt,
			"assign:mem:index":        heapStoreStmt,
		},
		// acc(...) in a clause with exactly one part.
		Inhale: map[string]func(r *jumpRun, e ast.Expr, s jumpState) jumpState{
			"form:acc": heapInhaleClause,
		},
		Exhale: map[string]func(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool){
			"form:acc": heapExhaleClause,
		},
		// An arbitrary pointer at a loop head: a fresh reference, never the
		// old one (the abstraction lane's finding 3).
		Fresh: map[string]func(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState){
			"pointer":    heapFreshPointer,
			"gpointer":   heapFreshPointer,
			"slice":      heapFreshSlice,
			"ghostslice": heapFreshSlice,
		},
		Zero: map[string]func(r *jumpRun, t *feType) any{
			"pointer":    heapZeroPointer,
			"gpointer":   heapZeroPointer,
			"slice":      heapZeroSlice,
			"ghostslice": heapZeroSlice,
		},
	})
}

// heapAcc splits acc(e) into e and nil, and acc(e, p) into e and p.
func heapAcc(e ast.Expr) (target, amount ast.Expr, is bool) {
	f, ok := feUnparen(e).(*feForm)
	if !ok || f.Op != "acc" || len(f.Args) < 1 || len(f.Args) > 2 {
		return nil, nil, false
	}
	target = feUnparen(f.Args[0])
	if len(f.Args) == 2 {
		amount = f.Args[1]
	}
	return target, amount, true
}

// heapAmountTerm is the amount of an acc as a RatSort amount, 1 when
// omitted. A wildcard is small == true. Values are read in the read state.
func heapAmountTerm(r *jumpRun, amount ast.Expr, read jumpState, at token.Position) (a HeapAmount, small bool, ok bool) {
	if amount == nil {
		return HeapFull(r.logic()), false, true
	}
	t, wild := heapCells{}.amount(r, amount, read)
	if wild {
		return HeapAmount{}, true, true
	}
	if t == nil || r.err != nil {
		return HeapAmount{}, false, false
	}
	a, err := HeapOfTerm(t, at)
	if err != nil {
		r.stop(err)
		return HeapAmount{}, false, false
	}
	return a, false, true
}

// heapSiteOf names the Gobra error of a demand from the reason the executor
// passed: a key of jumpSites, or a reason that failure made, SITE:WHY after
// the prefix that GobraID takes off.
func heapSiteOf(reason string) string {
	if site := jumpSites[reason]; site != "" {
		return site
	}
	if id, own := GobraID(reason); own {
		reason = id
	}
	site, _, _ := strings.Cut(reason, ":")
	return site
}

// heapInhaleClause is a requires acc(...): gains the amount at each cell.
func heapInhaleClause(r *jumpRun, e ast.Expr, s jumpState) jumpState {
	target, amount, is := heapAcc(e)
	if !is {
		heapRefuse(r, e.Pos(), "a malformed acc")
		return s
	}
	at := pos(r, e.Pos())
	a, small, ok := heapAmountTerm(r, amount, s, at)
	if !ok {
		return s
	}
	leaves, facts, ok := heapLeavesOf(r, target, s)
	if !ok {
		return s
	}
	b := r.logic()
	// The reference terms' facts are true in every execution.
	r.always(facts...)
	for _, c := range leaves {
		if small {
			// A wildcard INHALED is a fresh c with 0 < c known of it, one for
			// each cell, and nothing bounds it above: HeapWildcardPart is for a
			// wildcard TAKEN, where 0 < c < held is a fact once 0 < held was
			// recorded. Here held is whatever the path had before, which may be
			// 0. So c is made here, defined by 0 < c, and that joins every
			// query that mentions it.
			a = HeapAmount{t: b.Fresh("heap-wild", heapRat())}
			r.define(a.t, b.Lt(heapZero(b), a.t))
		}
		s = heapGain(r, s, c.loc, a, nil, at)
	}
	return heapSettled(r, s, at)
}

// heapExhaleClause is an assert, an ensures or an exhale acc(...): takes the
// amount from each cell, in order, or fails with the site's permission error.
func heapExhaleClause(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool) {
	target, amount, is := heapAcc(e)
	if !is {
		heapRefuse(r, e.Pos(), "a malformed acc")
		return s, false
	}
	a, small, ok := heapAmountTerm(r, amount, read, at)
	if !ok {
		return s, false
	}
	leaves, facts, ok := heapLeavesOf(r, target, read)
	if !ok {
		return s, false
	}
	b := r.logic()
	r.always(facts...)
	site := heapSiteOf(reason)
	for _, c := range leaves {
		if small {
			// Something is held, then the part taken is less than what is held.
			held := heapStoreOf(r, s, at).Held(c.loc)
			if s, ok = heapCheck(r, s, failure(site, "permission_error"), at, b.Lt(heapZero(b), held.t)); !ok {
				return s, false
			}
			// The fact 0 < c < held goes into the STATE, now that 0 < held was
			// recorded on this path. It is not a definition: a definition joins
			// every query that mentions c, on every path, and for held == 0 no
			// c has 0 < c < held (the integrator's correction).
			part, _, fact := HeapWildcardPart(b, held)
			s = heapKnow(s, []*logic.Term{fact})
			a = part
		}
		if s, ok = heapTake(r, s, c.loc, a, site, at); !ok {
			return s, false
		}
	}
	return heapSettled(r, s, at), r.err == nil
}

// heapPointerEq is p == q and p != q, for two pointers or a pointer and nil:
// equality of the references (PointerEncoding.scala:44-47). For pointers to a
// type of size zero Go leaves the answer open, and Gobra gives an unknown
// value unless one of them is nil or both are one expression
// (TypeEncoding.scala:198-213). There only the comparison with the literal
// nil has a meaning here, which is exact; every other one is refused
// (TYPING.md, T54). Slices need no such check: Gobra compares their terms and
// never the pointers in them.
func heapPointerEq(r *jumpRun, e ast.Expr, s jumpState) any {
	x := e.(*ast.BinaryExpr)
	if !heapIsNil(r, x.X) && !heapIsNil(r, x.Y) {
		for _, side := range []ast.Expr{x.X, x.Y} {
			t := feTypeOf(r, side)
			if feBad(t) || !feIsPointer(feUnder(feSingle(t))) {
				heapRefuse(r, side.Pos(), "a comparison with %s, which is not known to be a pointer", feExprStem(side))
				return sliceFalse
			}
			if tySizeZero(feUnder(feSingle(t)).Elem) {
				heapRefuse(r, e.Pos(), "a comparison of pointers to a type of size zero, which Go leaves open")
				return sliceFalse
			}
		}
	}
	eq := r.logic().Eq(heapPointerTerm(r, x.X, s), heapPointerTerm(r, x.Y, s))
	if x.Op == token.NEQ {
		eq = r.logic().Not(eq)
	}
	return termBool(eq)
}

// heapIsNil reports whether e is the literal nil, not a variable of that name.
func heapIsNil(r *jumpRun, e ast.Expr) bool {
	l, ok := r.lowering.(feLowered)
	if !ok {
		return false
	}
	_, is := feIsNil(l.c, e)
	return is
}

// heapPointerTerm is the reference term of an operand of a pointer
// comparison: a pointer value, or nil.
func heapPointerTerm(r *jumpRun, e ast.Expr, s jumpState) *logic.Term {
	if heapIsNil(r, e) {
		return HeapNilRef(r.logic()).t
	}
	if p, ok := r.value(e, s).(heapPointer); ok {
		return p.ref.t
	}
	heapRefuse(r, e.Pos(), "%s is not a pointer", feExprStem(e))
	return HeapNilRef(r.logic()).t
}

// heapNewStruct is &T{..}: a fresh struct or array in memory with every cell owned
// in full and the literal's values. Values are read in the state before
// anything is made.
func heapNewStruct(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	x := e.(*ast.UnaryExpr)
	t, values := feTypeOf(r, x.X), map[string]any{}
	if feBad(t) {
		heapRefuse(r, x.X.Pos(), "& of a literal that was not checked")
		return heapPointer{}, s
	}
	if !heapInitial(r, x.X, t, "", s, values) {
		return heapPointer{}, s
	}
	return heapAllocate(r, t, values, s, x.X.Pos())
}

// heapInitial reads the value of e for memory of type t into one value for
// each cell, by heapLeaf.path. It is evaluated once, before anything is
// written.
func heapInitial(r *jumpRun, e ast.Expr, t *feType, path string, s jumpState, out map[string]any) bool {
	v := tyInto(r, e, t, s)
	return r.err == nil && heapSplit(r, v, t, path, out, e.Pos())
}

// heapArrayMoved refuses to put the value of e into memory of type t if that
// has an array in it and e is itself a place in memory. Gobra gives the
// permission of the target away, and reads e only when it takes it back
// (TypeEncoding.scala:172-181, ArrayEncoding.scala:433-442). So if both are
// one array its values are then unknown (PROOFS2.md, P18), and the error of a
// missing permission to e is that of an inhale, which no fixture shows (P19).
func heapArrayMoved(r *jumpRun, e ast.Expr, t *feType) bool {
	if !heapHasArray(t) || !tyChecker(r).c.shared(e) {
		return false
	}
	heapRefuse(r, e.Pos(), "a whole array in memory that is copied to memory")
	return true
}

// heapHasArray reports whether a value of type t is an array or has one in it.
func heapHasArray(t *feType) bool {
	u := feUnder(feSingle(t))
	return u.Kind == "array" || u.Kind == "struct" &&
		slices.ContainsFunc(u.Fields, func(f feFieldType) bool { return heapHasArray(f.Type) })
}

// heapSplit gives the parts of v, a value of type t, to the cells of a place
// of that type: those of heapLeaves, by path. heapJoin is its inverse.
func heapSplit(r *jumpRun, v any, t *feType, path string, out map[string]any, at token.Pos) bool {
	if feBad(feSingle(t)) {
		heapRefuse(r, at, "a value of a type that was not checked, stored in memory")
		return false
	}
	switch u := feUnder(feSingle(t)); u.Kind {
	case "struct":
		w, ok := v.(tyStruct)
		if !ok || len(w.parts) != len(u.Fields) {
			heapRefuse(r, at, "a struct value of another form, stored in memory")
			return false
		}
		for i, f := range u.Fields {
			if !heapSplit(r, w.parts[i], f.Type, path+"."+strconv.Itoa(i), out, at) {
				return false
			}
		}
	case "array":
		w, ok := v.(tyArray)
		if !ok || u.Len == nil || u.Len.Cmp(big.NewInt(heapMaxCells)) > 0 {
			heapRefuse(r, at, "an array value of another form or of more than %d elements, stored in memory", heapMaxCells)
			return false
		}
		for i := range u.Len.Int64() {
			if !heapSplit(r, w.at(r, sliceNum(i)), u.Elem, heapIndexPath(path, i), out, at) {
				return false
			}
		}
	default:
		out[path] = v
	}
	return r.err == nil
}

// heapJoin is the value of type t whose parts are the terms of its cells, by
// path. The type has cells for all of them (heapLeaves).
func heapJoin(r *jumpRun, t *feType, path string, cells map[string]*logic.Term, at token.Pos) any {
	t = feSingle(t)
	switch u := feUnder(t); u.Kind {
	case "struct":
		out := tyStruct{t: t, parts: make([]any, len(u.Fields))}
		for i, f := range u.Fields {
			out.parts[i] = heapJoin(r, f.Type, path+"."+strconv.Itoa(i), cells, at)
		}
		return out
	case "array":
		elems := make([]any, u.Len.Int64())
		for i := range elems {
			elems[i] = heapJoin(r, u.Elem, heapIndexPath(path, int64(i)), cells, at)
		}
		v, _ := tyColumns(r, t, elems, at) // stops the run if it cannot
		return v
	}
	term := cells[path]
	if term == nil {
		heapRefuse(r, at, "a part of a value without a cell")
		return sliceNum(0)
	}
	return heapValueOfSort(r, term, term.Sort(), t)
}

// heapAddressValue is &x for a dereference, a field or an element: the
// pointer to that cell, as a heapPointer.
func heapAddressValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := e.(*ast.UnaryExpr)
	loc, facts, ok := heapAddressOf(r, x.X, s)
	if !ok {
		return heapPointer{}
	}
	r.always(facts...)
	return heapPointer{ref: loc.Ref}
}

// heapReadValue is *p, p.f, a[i], or x declared with @: the value of the
// place, from its cells. The goal for each cell is 0 < held under
// permission_error, and the site is the executor's: a read in an assert
// reports assert_error, in a condition conditional_error, in a contract
// contract_not_well_formed. Where it is empty, r.defined refuses, which is
// right. Only the elements of an array read whole have the site load_error:
// Gobra reads them with a function that requires all of them
// (ArrayEncoding.scala:225-237).
//
// Each value is one term: a nested Ite over the chunks in order with a fresh
// constant last (ReadTerm). A Values handler has no state to add facts to,
// and a definition joins every query that mentions the constant, on every
// path; the implications Read returns could be unsatisfiable there if two
// chunks at one location had different values, which only store.Facts, on the
// path, excludes. The Ite always has a solution, and means the same wherever
// store.Facts holds.
func heapReadValue(r *jumpRun, e ast.Expr, s jumpState) any {
	at := pos(r, e.Pos())
	loc, facts, ok := heapLocOfRead(r, e, s)
	if !ok {
		return sliceNum(0)
	}
	t := feSingle(feTypeOf(r, e))
	if feBad(t) {
		heapRefuse(r, e.Pos(), "a read of a place whose type was not checked")
		return sliceNum(0)
	}
	leaves, more, ok := heapLeaves(r, loc, t, "", e.Pos())
	if !ok {
		return sliceNum(0)
	}
	r.always(append(facts, more...)...)
	h, cells := heapStoreOf(r, s, at), map[string]*logic.Term{}
	for _, c := range leaves {
		v, held, _ := h.ReadTerm(c.loc)
		if strings.Contains(c.path, "[") {
			s, ok = heapCheck(r, s, failure("load_error", "permission_error"), at, held)
		} else {
			s, ok = r.defined(s, termBool(held), "permission_error", at)
		}
		if !ok || r.err != nil {
			return sliceNum(0)
		}
		cells[c.path] = v
	}
	return heapJoin(r, t, "", cells, e.Pos())
}

// heapLocOfRead is the location a READ names: *p, p.f, a[i], or x declared
// with @. Unlike
// heapLocOf it does not unwrap a leading &.
func heapLocOfRead(r *jumpRun, e ast.Expr, s jumpState) (HeapLoc, []*logic.Term, bool) {
	e = feUnparen(e)
	switch x := e.(type) {
	case *ast.StarExpr:
		return heapLocOf(r, x.X, s)
	case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr:
		return heapAddressOf(r, e, s)
	}
	heapRefuse(r, e.Pos(), "%s is not a cell", feExprStem(e))
	return HeapLoc{}, nil, false
}

// heapValueOfSort is a cell's value as the executor holds it: a sliceInt,
// a sliceBool, or a pointer.
func heapValueOfSort(r *jumpRun, v *logic.Term, sort *logic.Sort, t *feType) any {
	switch {
	case sort.Equal(logic.IntSort()):
		return r.termInt(v)
	case sort.Equal(logic.BoolSort()):
		return termBool(v)
	case sort.Equal(heapRefSort()):
		return heapPointer{ref: HeapRef{t: v}}
	case sort.Equal(tyStringSort):
		return collValue{v}
	case sort.Equal(heapSliceSort()) && !feBad(t):
		return heapSliceOf(r, v, heapElemSort(r, feUnder(t).Elem, token.NoPos))
	}
	heapRefuse(r, token.NoPos, "a cell of a sort this lane does not return")
	return sliceNum(0)
}

// heapStoreStmt is *p = v, p.f = v or a[i] = v, and the same with += and -=,
// ++ and --: for each cell of the place, in order, the write rule held >= 1
// under assignment_error, then every chunk at the cell zeroed and one chunk
// with the full permission and the new value (StructEncoding.scala: a struct
// is assigned field by field). assignKeys sends an ast.IncDecStmt here too.
func heapStoreStmt(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	// First of all: the reads of the right side and of the place report the
	// site of this statement too, and nothing set it before (PROOFS2.md,
	// P3). It is not put back: every statement sets its own.
	r.site = "assignment_error"
	target, value, sign, ok := heapAssignment(st)
	if !ok {
		heapRefuse(r, st.Pos(), "a store of another shape than one value through one location")
		return
	}
	t := feSingle(feTypeOf(r, target))
	if feBad(t) {
		heapRefuse(r, st.Pos(), "a store to a place whose type was not checked")
		return
	}
	if sign != 0 && feScalar(t) != "int" {
		heapRefuse(r, st.Pos(), "+= or -= of a cell that is not an integer")
		return
	}
	// The right side is read before anything is written, as Viper does.
	values := map[string]any{"": sliceNum(1)}
	if value != nil && heapArrayMoved(r, value, t) || value != nil && !heapInitial(r, value, t, "", s, values) {
		return
	}
	loc, facts, ok := heapLocOfRead(r, target, s)
	if !ok {
		return
	}
	leaves, more, ok := heapLeaves(r, loc, t, "", st.Pos())
	if !ok {
		return
	}
	r.always(append(facts, more...)...)
	if s, ok = heapStoreCells(r, leaves, values, sign, s, st.Pos()); ok {
		next(s)
	}
}

// heapStoreCells writes to each cell of a place the value of its path, in
// order. With a sign it is x = x op e of the one cell of an integer.
func heapStoreCells(r *jumpRun, leaves []heapLeaf, values map[string]any, sign int, s jumpState, p token.Pos) (jumpState, bool) {
	at, ok := pos(r, p), true
	b := r.logic()
	for _, c := range leaves {
		term := heapValueTerm(r, values[c.path], c.loc.Sort, at)
		if r.err != nil {
			return s, false
		}
		if !term.Sort().Equal(c.loc.Sort) {
			heapRefuse(r, p, "a value of another sort than the cell it is stored in")
			return s, false
		}
		h := heapStoreOf(r, s, at)
		if sign != 0 { // x op= e is x = x op e, so x is read, with its own demand
			old, held, _ := h.ReadTerm(c.loc)
			if s, ok = r.defined(s, termBool(held), "permission_error", at); !ok {
				return s, false
			}
			if sign > 0 {
				term = b.Add(old, term)
			} else {
				term = b.Sub(old, term)
			}
		}
		out, goals, _ := h.Write(c.loc, term)
		if s, ok = heapCheck(r, s, failure("assignment_error", "permission_error"), at, goals...); !ok {
			return s, false
		}
		s = heapPut(s, out)
	}
	return heapSettled(r, s, at), r.err == nil
}

// heapAssignment is an assignment of one value to one place: the place, the
// value, nil for the 1 of ++ and --, and the sign of the value for an
// assignment that adds to the old one or takes from it, 0 for a plain one.
func heapAssignment(st ast.Stmt) (target, value ast.Expr, sign int, ok bool) {
	switch x := st.(type) {
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			return nil, nil, 0, false
		}
		switch x.Tok {
		case token.ASSIGN:
			return x.Lhs[0], x.Rhs[0], 0, true
		case token.ADD_ASSIGN:
			return x.Lhs[0], x.Rhs[0], 1, true
		case token.SUB_ASSIGN:
			return x.Lhs[0], x.Rhs[0], -1, true
		}
	case *ast.IncDecStmt:
		if x.Tok == token.INC {
			return x.X, nil, 1, true
		}
		return x.X, nil, -1, true
	}
	return nil, nil, 0, false
}

// heapValueTerm is the logic term of the value being stored.
func heapValueTerm(r *jumpRun, v any, sort *logic.Sort, at token.Position) *logic.Term {
	switch u := v.(type) {
	case sliceInt:
		return r.intTerm(u)
	case sliceBool:
		return r.boolTerm(u)
	case interface{ term(*jumpRun) *logic.Term }:
		return u.term(r)
	}
	r.stop(unsupported(at, "heap: a stored value this lane cannot read as a term"))
	return r.logic().Fresh("heap:none", sort)
}

// heapNewValue is new(T): a fresh cell holding the zero of T, owned in full.
func heapNewValue(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	x := e.(*ast.CallExpr)
	if len(x.Args) != 1 {
		heapRefuse(r, e.Pos(), "new of %d arguments", len(x.Args))
		return heapPointer{}, s
	}
	t := feTypeOf(r, x.Args[0])
	if feBad(t) {
		heapRefuse(r, e.Pos(), "new of a type that was not checked")
		return heapPointer{}, s
	}
	return heapAllocate(r, t, nil, s, e.Pos())
}

// heapAllocate makes memory of the type t that nothing else has, every cell
// of it owned in full, with the value for the cell in values, by
// heapLeaf.path, or the zero of its type: new(T), & of a literal, make, a
// slice literal and a variable declared with @. The caller read the values
// before the memory exists. That it is not nil follows from what is held; so
// of memory without cells it is not known, as in Gobra (in.New inhales the
// footprint and the values, and no more: TypeEncoding.scala:371).
func heapAllocate(r *jumpRun, t *feType, values map[string]any, s jumpState, p token.Pos) (heapPointer, jumpState) {
	b, at := r.logic(), pos(r, p)
	ref := HeapRef{t: b.Fresh("heap:new", heapRefSort())}
	leaves, facts, ok := heapLeaves(r, HeapLoc{Ref: ref, Sort: heapElemSort(r, t, p)}, t, "", p)
	if !ok {
		return heapPointer{}, s
	}
	r.always(facts...)
	for _, c := range leaves {
		var term *logic.Term // nil is content that nothing is known of
		v, given := heapGiven(values, c.path)
		if _, unknown := v.(heapUnknown); !given {
			term = heapZeroOf(r, c.loc.Sort)
		} else if !unknown {
			term = heapValueTerm(r, v, c.loc.Sort, at)
		}
		if r.err == nil && term != nil && !term.Sort().Equal(c.loc.Sort) {
			heapRefuse(r, p, "a value of another sort than the cell it is stored in")
		}
		if r.err != nil {
			return heapPointer{}, s
		}
		s = heapGain(r, s, c.loc, HeapFull(b), term, at)
	}
	return heapPointer{ref: ref}, heapSettled(r, s, at)
}

// heapZeroOf is the zero of a cell's sort: 0, false, "", or nil.
func heapZeroOf(r *jumpRun, sort *logic.Sort) *logic.Term {
	b := r.logic()
	switch {
	case sort.Equal(logic.IntSort()):
		return b.Int(0)
	case sort.Equal(logic.BoolSort()):
		return b.False()
	case sort.Equal(heapRefSort()):
		return HeapNilRef(b).t
	case sort.Equal(tyStringSort):
		return tyString(r, "").t
	case sort.Equal(heapSliceSort()):
		return heapNilSlice(r, sort).t // the term does not depend on the elements
	}
	return b.Fresh("heap:zero", sort)
}

// heapFreshPointer is an arbitrary pointer of the type at a loop head: a
// fresh reference. The old one would leave a pointer a loop assigns
// unchanged at the head, a false proof.
func heapFreshPointer(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	return heapPointer{ref: HeapRef{t: r.logic().Fresh("heap:pointer", heapRefSort())}}, s
}

// heapZeroPointer is the zero of a pointer type: nil.
func heapZeroPointer(r *jumpRun, t *feType) any {
	return heapPointer{ref: HeapNilRef(r.logic())}
}

func init() { heapRegister() }
