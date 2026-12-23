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
			"un:*":          heapReadValue,
			"sel:pointer":   heapReadValue,
			"index:pointer": heapReadValue,
			"index:slice":   heapReadValue,
			// x, x.f and x[i] for x declared with @, and the address of one: the
			// place starts at the reference that the executor holds under the
			// name (raw_heap_shared.go).
			"mem:name":  heapReadValue,
			"mem:sel":   heapReadValue,
			"mem:index": heapReadValue,
			"un:&:mem":  heapAddressValue,
			// p == q and p != q: equality of two references. Gobra's encoding is
			// EqCmp of the two Ref terms (PointerEncoding.scala); a nil on either
			// side is the nil reference. KEYS.md: 45 and 32 files.
			"bin:==:pointer": heapPointerEq,
			"bin:!=:pointer": heapPointerEq,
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
		},
		// A store through a location. assignKeys gives "assign:" + each key of
		// the left side; := and several values stay with the core.
		Stmts: map[string]func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)){
			"assign:un:*":          heapStoreStmt,
			"assign:sel:pointer":   heapStoreStmt,
			"assign:index:pointer": heapStoreStmt,
			"assign:index:slice":   heapStoreStmt,
			"assign:mem:name":      heapStoreStmt,
			"assign:mem:sel":       heapStoreStmt,
			"assign:mem:index":     heapStoreStmt,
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
			"pointer": heapFreshPointer,
		},
		Zero: map[string]func(r *jumpRun, t *feType) any{
			"pointer": heapZeroPointer,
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

// heapPutFacts returns s with the heap store h and the store's section 3
// facts known. Those facts hold only on the path, so they go into the
// state, never into r.always. Call it only AFTER the operation's goals were
// checked: held <= 1 for a store whose amounts are not yet known to be
// non-negative admits a negative amount. For an inhale, that is after
// 0 <= amount; so the inhale paths below put the store in first, check, and
// assume the facts last.
func heapPutFacts(r *jumpRun, s jumpState, h *HeapStore) jumpState {
	s = heapPut(s, h)
	return heapKnow(s, h.Facts(r.logic()))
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
	return s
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
	return s, r.err == nil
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
			if feBad(t) || feUnder(feSingle(t)).Kind != "pointer" {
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

// heapNewStruct is &T{..}: a fresh struct in memory with every cell owned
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

// heapInitial reads the value e of type t, for memory that starts with it,
// into one value for each cell, by heapLeaf.path. The fields of a struct
// literal are given in order, or by name; one that is not given has no entry
// and starts with its zero. A struct value of another form belongs to the
// types lane and is refused.
func heapInitial(r *jumpRun, e ast.Expr, t *feType, path string, s jumpState, out map[string]any) bool {
	e = feUnparen(e)
	u := feUnder(t)
	if u.Kind != "struct" {
		out[path] = r.value(e, s)
		return r.err == nil
	}
	lit, ok := e.(*ast.CompositeLit)
	if !ok {
		heapRefuse(r, e.Pos(), "a struct value that is no literal, stored in memory")
		return false
	}
	keyed := len(lit.Elts) != 0 && isKeyed(lit.Elts[0])
	if !keyed && len(lit.Elts) != 0 && len(lit.Elts) != len(u.Fields) {
		heapRefuse(r, lit.Pos(), "a struct literal with %d values for %d fields", len(lit.Elts), len(u.Fields))
		return false
	}
	given := map[int]bool{}
	for i, el := range lit.Elts {
		if kv, is := el.(*ast.KeyValueExpr); is != keyed {
			heapRefuse(r, el.Pos(), "a struct literal mixing keyed and positional fields")
			return false
		} else if is {
			key, named := kv.Key.(*ast.Ident)
			if !named {
				heapRefuse(r, kv.Key.Pos(), "a struct literal with a key that is not a field name")
				return false
			}
			if i = fieldIndex(u.Fields, key.Name); i < 0 || given[i] {
				heapRefuse(r, kv.Key.Pos(), "field %s, which the struct does not have or which is given twice", key.Name)
				return false
			}
			el = kv.Value
		}
		given[i] = true
		if !heapInitial(r, el, u.Fields[i].Type, path+"."+strconv.Itoa(i), s, out) {
			return false
		}
	}
	return true
}

func isKeyed(e ast.Expr) bool {
	_, ok := e.(*ast.KeyValueExpr)
	return ok
}

func fieldIndex(fields []feFieldType, name string) int {
	for i := range fields {
		if fields[i].Name == name {
			return i
		}
	}
	return -1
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

// heapReadValue is *p, p.f or a[i]: the value of the cell. It is one fresh
// constant v, defined by the facts Read returns: for every chunk that may
// be at the cell, same && 0 < amount ==> v == value. Those facts join every
// query that mentions v. The read's own goal, 0 < held, is r.defined under
// permission_error.
func heapReadValue(r *jumpRun, e ast.Expr, s jumpState) any {
	loc, facts, ok := heapLocOfRead(r, e, s)
	if !ok || !heapCell(r, loc, pos(r, e.Pos())) {
		return sliceNum(0)
	}
	r.always(facts...)
	h := heapStoreOf(r, s, pos(r, e.Pos()))
	// One term: a nested Ite over the chunks in order with a fresh constant
	// last. A Values handler has no state to add facts to, and a definition
	// joins every query that mentions the constant, on every path; the
	// implications Read returns could be unsatisfiable there if two chunks
	// at one location had different values, which only store.Facts, on the
	// path, excludes. The Ite always has a solution, and means the same
	// wherever store.Facts holds.
	// r.site is the executor's: a read in an assert reports assert_error, in
	// a condition conditional_error, in a loop condition for_loop_error, in
	// a contract contract_not_well_formed. Where it is empty, r.defined
	// refuses, which is right.
	v, held, _ := h.ReadTerm(loc)
	if _, ok = r.defined(s, termBool(held), "permission_error", pos(r, e.Pos())); !ok {
		return sliceNum(0)
	}
	return heapValueOfSort(r, v, loc.Sort)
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
func heapValueOfSort(r *jumpRun, v *logic.Term, sort *logic.Sort) any {
	switch {
	case sort.Equal(logic.IntSort()):
		return r.termInt(v)
	case sort.Equal(logic.BoolSort()):
		return termBool(v)
	case sort.Equal(heapRefSort()):
		return heapPointer{ref: HeapRef{t: v}}
	}
	heapRefuse(r, token.NoPos, "a cell of a sort this lane does not return")
	return sliceNum(0)
}

// heapStoreStmt is *p = v, p.f = v or a[i] = v, and the same with += and -=,
// ++ and --: the write rule held >= 1 under assignment_error, then every
// chunk at the cell zeroed and one chunk with the full permission and the
// new value. assignKeys sends an ast.IncDecStmt here too.
func heapStoreStmt(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	// First of all: the reads of the right side and of the place report the
	// site of this statement too, and nothing set it before (PROOFS2.md,
	// P3). It is not put back: every statement sets its own.
	r.site = "assignment_error"
	at := pos(r, st.Pos())
	target, value, sign, ok := heapAssignment(st)
	if !ok {
		heapRefuse(r, st.Pos(), "a store of another shape than one value through one location")
		return
	}
	// The right side is read before anything is written, as Viper does.
	var v any
	if value != nil {
		if v = r.value(value, s); r.err != nil {
			return
		}
	}
	loc, facts, ok := heapLocOfRead(r, target, s)
	if !ok || !heapCell(r, loc, at) {
		return
	}
	r.always(facts...)
	b := r.logic()
	term := b.Int(1)
	if value != nil {
		term = heapValueTerm(r, v, loc.Sort, at)
	}
	if r.err != nil {
		return
	}
	if !term.Sort().Equal(loc.Sort) {
		heapRefuse(r, st.Pos(), "a value of another sort than the cell it is stored in")
		return
	}
	h := heapStoreOf(r, s, at)
	if sign != 0 { // x op= e is x = x op e, so x is read, with its own demand
		if !loc.Sort.Equal(logic.IntSort()) {
			heapRefuse(r, st.Pos(), "+= or -= of a cell that is not an integer")
			return
		}
		old, held, _ := h.ReadTerm(loc)
		if s, ok = r.defined(s, termBool(held), "permission_error", at); !ok {
			return
		}
		if sign > 0 {
			term = b.Add(old, term)
		} else {
			term = b.Sub(old, term)
		}
	}
	out, goals, _ := h.Write(loc, term)
	if s, ok = heapCheck(r, s, failure("assignment_error", "permission_error"), at, goals...); !ok {
		return
	}
	next(heapPutFacts(r, s, out))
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
// heapLeaf.path, or the zero of its type: new(T), &T{..} and a variable
// declared with @. The caller read the values before the memory exists.
func heapAllocate(r *jumpRun, t *feType, values map[string]any, s jumpState, p token.Pos) (heapPointer, jumpState) {
	b, at := r.logic(), pos(r, p)
	ref := HeapRef{t: b.Fresh("heap:new", heapRefSort())}
	// It is not nil, in every execution.
	r.always(b.Not(b.Eq(ref.t, HeapNilRef(b).t)))
	leaves, facts, ok := heapLeaves(r, HeapLoc{Ref: ref, Sort: heapElemSort(r, t, p)}, t, "", p)
	if !ok {
		return heapPointer{}, s
	}
	r.always(facts...)
	for _, c := range leaves {
		term := heapZeroOf(r, c.loc.Sort)
		if v, given := values[c.path]; given {
			term = heapValueTerm(r, v, c.loc.Sort, at)
		}
		if r.err == nil && !term.Sort().Equal(c.loc.Sort) {
			heapRefuse(r, p, "a value of another sort than the cell it is stored in")
		}
		if r.err != nil {
			return heapPointer{}, s
		}
		s = heapGain(r, s, c.loc, HeapFull(b), term, at)
	}
	return heapPointer{ref: ref}, s
}

// heapZeroOf is the zero of a cell's sort: 0, false, or nil.
func heapZeroOf(r *jumpRun, sort *logic.Sort) *logic.Term {
	b := r.logic()
	switch {
	case sort.Equal(logic.IntSort()):
		return b.Int(0)
	case sort.Equal(logic.BoolSort()):
		return b.False()
	case sort.Equal(heapRefSort()):
		return HeapNilRef(b).t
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
