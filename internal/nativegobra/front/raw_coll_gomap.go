package front

import (
	"go/ast"
	"go/token"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Go maps, lane collections. docs/parity-lanes/collections/GOMAP.md has the rules
// with their lines in MapEncoding.scala, which the numbers below refer to. Not compiled.
//
// The value of a map is a reference, a heapPointer, and what it refers to is one cell
// of the heap's store that holds a dictionary (:46-51, :413-425). So aliasing,
// permission, and what a loop or a call forgets are the store's, as for *p. This file
// adds what is special to maps: a nil map reads as an empty one, an absent key as zero.

func init() {
	feAddLowering("go maps", feLowering{
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"index:gomap":          collMapIndexValue,
			"call:len:gomap":       collMapLenValue,
			"form:domain of:gomap": collMapDomainValue,
			"form:to dict:gomap":   collMapDictValue,
			"form:old:gomap":       collOldValue,
			// A map is compared with nil only: equality of references.
			"bin:==:gomap": heapPointerEq,
			"bin:!=:gomap": heapPointerEq,
		},
		Several: map[string]func(*jumpRun, ast.Expr, jumpState) ([]any, jumpState){
			"index:gomap": collMapSeveral,
		},
		Makes: map[string]func(*jumpRun, ast.Expr, jumpState) (any, jumpState){
			"call:make:gomap": collMapMake,
			"lit:gomap":       collMapLit,
		},
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"assign:index:gomap": collMapAssign,
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){"gomap": heapFreshPointer},
		Zero:  map[string]func(*jumpRun, *feType) any{"gomap": heapZeroPointer},
	})
}

// ---- keys and values as terms

// collPart is how the values of a type are kept in a dictionary: the sort, and the
// value of the executor that a term of that sort is.
type collPart struct {
	t    *feType
	sort *logic.Sort
	give func(*logic.Term) any
	// fields has the parts of a struct, whose sort is a datatype.
	fields []collPart
}

// collStruct is the one constructor of the datatype of a struct.
const collStruct = "struct"

// collPartOf is the collPart of a type. It stops the run for a type whose values are
// not all the terms of one sort, such as a sized integer or an array: a term out of
// range would make a false counterexample.
func collPartOf(r *jumpRun, t *feType, at token.Pos) (p collPart, ok bool) {
	if sort, give, ok := absOf(r).sortOf(t); ok {
		return collPart{t: t, sort: sort, give: give}, true
	}
	if !feBad(feSingle(t)) {
		switch u := feUnder(feSingle(t)); u.Kind {
		case "gomap", "gpointer":
			return collPart{t: t, sort: heapRefSort(), give: func(x *logic.Term) any { return heapPointer{ref: HeapRef{t: x}} }}, true
		case "slice", "ghostslice":
			elem := heapElemSort(r, u.Elem, at)
			return collPart{t: t, sort: heapSliceSort(), give: func(x *logic.Term) any { return heapSliceOf(r, x, elem) }}, r.err == nil
		case "string":
			return collPart{t: t, sort: collSort(u), give: func(x *logic.Term) any { return collValue{x} }}, true
		case "struct":
			return collStructPart(r, t, u, at)
		}
	}
	r.stop(unsupported(r.at(at), "a map with keys or values of type %s", t))
	return collPart{}, false
}

// collStructPart keeps a struct as a term with one part for each field. The solver
// knows that there are no other values, so a struct read from a map is its fields.
func collStructPart(r *jumpRun, t, u *feType, at token.Pos) (collPart, bool) {
	p := collPart{t: t}
	var names []string
	var parts []logic.Field
	for i, f := range u.Fields {
		in, ok := collPartOf(r, f.Type, at)
		if !ok {
			return collPart{}, false
		}
		p.fields = append(p.fields, in)
		names = append(names, in.sort.String())
		parts = append(parts, logic.Field{Name: strconv.Itoa(i), Sort: in.sort})
	}
	b := r.logic()
	p.sort = b.Datatype("go struct(" + strings.Join(names, ", ") + ")") // no ADT has such a name
	if len(p.sort.Constructors()) == 0 {
		b.Constructors(p.sort, logic.Constructor{Name: collStruct, Fields: parts})
	}
	return p, true
}

// term is a value of the executor as a term, or nil after it stopped the run.
func (p collPart) term(r *jumpRun, v any, at token.Pos) *logic.Term {
	if r.err != nil {
		return nil
	}
	var out *logic.Term
	if p.fields == nil && p.give != nil {
		out = r.feTerm(v)
	} else if w, ok := v.(tyStruct); ok && len(w.parts) == len(p.fields) {
		args := make([]*logic.Term, len(p.fields))
		for i, f := range p.fields {
			if args[i] = f.term(r, w.parts[i], at); args[i] == nil {
				return nil
			}
		}
		out = r.logic().Construct(p.sort, collStruct, args...)
	}
	if out == nil || !out.Sort().Equal(p.sort) {
		r.stop(unsupported(r.at(at), "a value of type %s in another form, in a map", p.t))
		return nil
	}
	return out
}

// value is the value of the executor that a term is.
func (p collPart) value(r *jumpRun, x *logic.Term) any {
	if p.give != nil {
		return p.give(x)
	}
	out := tyStruct{t: feSingle(p.t)}
	for i, f := range p.fields {
		out.parts = append(out.parts, f.value(r, r.logic().Field(x, collStruct, strconv.Itoa(i))))
	}
	return out
}

// comparable is isComparable of a key: that of the interfaces in it, since the typing
// has refused types that never are (Comparability.scala, StructEncoding.scala:251-270).
func (p collPart) comparable(r *jumpRun, v any) *logic.Term {
	b := r.logic()
	switch v := v.(type) {
	case absItf:
		return absOf(r).comparable(v)
	case tyStruct:
		out := b.True()
		for i, f := range p.fields {
			out = b.And(out, f.comparable(r, v.parts[i]))
		}
		return out
	}
	return b.True()
}

// ---- a map and its cell

type collMap struct {
	cell      HeapLoc // the reference is the value of the map
	key, elem collPart
}

// collMapOf is the map of type t with the reference ref.
func collMapOf(r *jumpRun, t *feType, ref HeapRef, at token.Pos) (m collMap, ok bool) {
	if feBad(feSingle(t)) || feUnder(feSingle(t)).Kind != "gomap" {
		r.stop(unsupported(r.at(at), "a map that was not checked"))
		return m, false
	}
	u := feUnder(feSingle(t))
	if m.key, ok = collPartOf(r, u.Key, at); !ok {
		return m, false
	}
	if collHasBlank(u.Key) {
		r.stop(unsupported(r.at(at), "a map key with a blank field, which Go does not compare"))
		return m, false
	}
	if m.elem, ok = collPartOf(r, u.Elem, at); !ok {
		return m, false
	}
	m.cell = HeapLoc{Ref: ref, Sort: logic.DictOf(m.key.sort, m.elem.sort)}
	return m, true
}

func collHasBlank(t *feType) bool {
	u := feUnder(feSingle(t))
	if u.Kind != "struct" {
		return false
	}
	for _, f := range u.Fields {
		if f.Name == "_" || collHasBlank(f.Type) {
			return true
		}
	}
	return false
}

// collMapAt is the map that e is.
func collMapAt(r *jumpRun, e ast.Expr, s jumpState) (m collMap, ok bool) {
	v := r.value(e, s)
	if r.err != nil {
		return m, false
	}
	p, ok := v.(heapPointer)
	if !ok {
		r.stop(unsupported(r.at(e.Pos()), "a map value in a form of its own"))
		return m, false
	}
	return collMapOf(r, feTypeOf(r, e), p.ref, e.Pos())
}

// collMapLeaf is what acc(e) of a map is about: its one cell (:338-352). The heap's
// heapLeavesOf calls it (REQUESTS.md section 13).
func collMapLeaf(r *jumpRun, e ast.Expr, s jumpState) ([]heapLeaf, []*logic.Term, bool) {
	m, ok := collMapAt(r, e, s)
	if !ok {
		return nil, nil, false
	}
	return []heapLeaf{{loc: m.cell}}, nil, true
}

func (m collMap) isNil(r *jumpRun) *logic.Term {
	b := r.logic()
	return b.Eq(m.cell.Ref.t, HeapNilRef(b).t)
}

// content is the dictionary in the cell. Reading it needs some permission, and
// unlessNil says that a nil map is not read: every reader but dict(m) asks for nil
// first (:74-115, :380-399).
func (m collMap) content(r *jumpRun, s jumpState, unlessNil bool, at token.Pos) (*logic.Term, jumpState) {
	d, goal, _ := heapStoreOf(r, s, r.at(at)).ReadTerm(m.cell)
	if unlessNil {
		goal = r.logic().Or(m.isNil(r), goal)
	}
	s, _ = r.defined(s, termBool(goal), "permission_error", r.at(at)) // if it fails, that point decides
	return d, s
}

// keyAt is the key that e is, converted to the key type, such as an interface.
func (m collMap) keyAt(r *jumpRun, e ast.Expr, s jumpState) (v any, k *logic.Term) {
	v = tyInto(r, e, m.key.t, s)
	return v, m.key.term(r, v, e.Pos())
}

// comparable records that a key can be compared (:429-443). The error is that of an
// assertion, whatever the statement is.
func (m collMap) comparable(r *jumpRun, key any, s jumpState, at token.Pos) jumpState {
	s, _ = r.check(s, termBool(m.key.comparable(r, key)), failure("assert_error", "key_not_comparable_reason"), r.at(at))
	return s
}

// has reads whether the key e is in the map, with its content and the key as a term.
// The order of the checks is that of Gobra: the permission, then the key.
func (m collMap) has(r *jumpRun, e ast.Expr, s jumpState, at token.Pos) (there, d, k *logic.Term, out jumpState) {
	v, k := m.keyAt(r, e, s)
	if r.err != nil {
		return nil, nil, nil, s
	}
	d, s = m.content(r, s, true, at)
	s = m.comparable(r, v, s, e.Pos())
	b := r.logic()
	return b.And(b.Not(m.isNil(r)), b.SetHas(b.DictKeys(d), k)), d, k, s
}

// collMapDone stops the run if a term was not well formed.
func collMapDone(r *jumpRun, at token.Pos) bool {
	if err := r.logic().Err(); r.err == nil && err != nil {
		r.stop(unsupported(r.at(at), "a map term is not well formed: %v", err))
	}
	return r.err == nil
}

// ---- reads

// collMapLookup is m[k] and whether k is in m (:380-399). An absent key gives the zero
// value.
func collMapLookup(r *jumpRun, e ast.Expr, s jumpState) (v any, there *logic.Term, out jumpState) {
	x := feUnparen(e).(*ast.IndexExpr)
	m, ok := collMapAt(r, x.X, s)
	if !ok {
		return nil, nil, s
	}
	there, d, k, s := m.has(r, x.Index, s, e.Pos())
	if r.err != nil {
		return nil, nil, s
	}
	zero := m.elem.term(r, tyZeroOf(r, m.elem.t), e.Pos())
	if r.err != nil {
		return nil, nil, s
	}
	b := r.logic()
	got := b.Ite(there, b.DictGet(d, k), zero)
	if !collMapDone(r, e.Pos()) {
		return nil, nil, s
	}
	return m.elem.value(r, got), there, s
}

func collMapIndexValue(r *jumpRun, e ast.Expr, s jumpState) any {
	v, _, _ := collMapLookup(r, e, s)
	return v
}

// collMapSeveral is v, ok := m[k] (:235-258).
func collMapSeveral(r *jumpRun, e ast.Expr, s jumpState) ([]any, jumpState) {
	v, there, s := collMapLookup(r, e, s)
	if r.err != nil {
		return nil, s
	}
	return []any{v, termBool(there)}, s
}

// collMapElem is k elem m (:90-103).
func collMapElem(r *jumpRun, f *feForm, s jumpState) any {
	m, ok := collMapAt(r, f.Args[1], s)
	if !ok {
		return nil
	}
	there, _, _, _ := m.has(r, f.Args[0], s, f.Pos())
	if r.err != nil || !collMapDone(r, f.Pos()) {
		return nil
	}
	return termBool(there)
}

// collMapLenValue is len(m): 0 for nil, else how many keys there are (:74-86).
func collMapLenValue(r *jumpRun, e ast.Expr, s jumpState) any {
	m, ok := collMapAt(r, feUnparen(e).(*ast.CallExpr).Args[0], s)
	if !ok {
		return nil
	}
	d, _ := m.content(r, s, true, e.Pos())
	b := r.logic()
	return collBuilt(r, e, func() *logic.Term { return b.Ite(m.isNil(r), b.Int(0), b.SetCard(b.DictKeys(d))) })
}

// collMapDomainValue is domain(m): empty for nil (:105-115).
func collMapDomainValue(r *jumpRun, e ast.Expr, s jumpState) any {
	m, ok := collMapAt(r, collFeForm(e).Args[0], s)
	if !ok {
		return nil
	}
	d, _ := m.content(r, s, true, e.Pos())
	b := r.logic()
	return collMapGhost(r, e, b.Ite(m.isNil(r), b.SetLit(m.key.sort), b.DictKeys(d)))
}

// collMapDictValue is dict(m), the content as it is now. Gobra does not ask for nil
// here (:129-130), so dict of a nil map is an error.
func collMapDictValue(r *jumpRun, e ast.Expr, s jumpState) any {
	m, ok := collMapAt(r, collFeForm(e).Args[0], s)
	if !ok {
		return nil
	}
	d, _ := m.content(r, s, false, e.Pos())
	return collMapGhost(r, e, d)
}

// collMapGhost is a set or dictionary made from a map. The collections have other
// sorts than maps for some types, such as pointers; those are refused.
func collMapGhost(r *jumpRun, e ast.Expr, x *logic.Term) any {
	if sort := collSort(feTypeOf(r, e)); r.err == nil && (sort == nil || !sort.Equal(x.Sort())) {
		r.stop(unsupported(r.at(e.Pos()), "a %s made from a map", feTypeOf(r, e)))
	}
	return collBuilt(r, e, func() *logic.Term { return x })
}

// ---- new maps and writes

// collMapNew is a map with the content d that nothing else has yet, owned in full.
func collMapNew(r *jumpRun, m collMap, d *logic.Term, s jumpState, at token.Pos) (any, jumpState) {
	if !collMapDone(r, at) {
		return nil, s
	}
	s = heapGain(r, s, m.cell, HeapFull(r.logic()), d, r.at(at))
	return heapPointer{ref: m.cell.Ref}, heapSettled(r, s, r.at(at))
}

func collMapFresh(r *jumpRun, t *feType, at token.Pos) (collMap, bool) {
	return collMapOf(r, t, HeapRef{t: r.logic().Fresh("heap:new", heapRefSort())}, at)
}

// collMapMake is make(M) or make(M, n), with 0 <= n (:204-233).
func collMapMake(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) == 0 || len(x.Args) > 2 {
		r.stop(unsupported(r.at(e.Pos()), "make of a map with %d arguments", len(x.Args)))
		return nil, s
	}
	m, ok := collMapFresh(r, feTypeOf(r, x.Args[0]), e.Pos())
	if !ok {
		return nil, s
	}
	b := r.logic()
	if len(x.Args) == 2 {
		n := r.int(x.Args[1], s)
		if r.err != nil {
			return nil, s
		}
		s, _ = r.check(s, termBool(b.Le(b.Int(0), r.intTerm(n))), gobraReason+"make_precondition_error", r.at(e.Pos()))
	}
	return collMapNew(r, m, b.DictEmpty(m.key.sort, m.elem.sort), s, e.Pos())
}

// collMapLit is map[K]V{k: v, ..}: each key is comparable, then all are different
// (:260-300).
func collMapLit(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	l := feUnparen(e).(*ast.CompositeLit)
	m, ok := collMapFresh(r, feTypeOf(r, l), e.Pos())
	if !ok {
		return nil, s
	}
	b := r.logic()
	d := b.DictEmpty(m.key.sort, m.elem.sort)
	var keys []*logic.Term
	for _, el := range l.Elts {
		kv, ok := el.(*ast.KeyValueExpr)
		if !ok {
			r.stop(unsupported(r.at(el.Pos()), "an element of a map without a key"))
			return nil, s
		}
		key, k := m.keyAt(r, kv.Key, s)
		if r.err != nil {
			return nil, s
		}
		s = m.comparable(r, key, s, kv.Key.Pos())
		v := m.elem.term(r, tyInto(r, kv.Value, m.elem.t, s), kv.Value.Pos())
		if r.err != nil {
			return nil, s
		}
		keys, d = append(keys, k), b.DictPut(d, k, v)
	}
	if len(keys) > 1 {
		s, _ = r.check(s, termBool(b.Distinct(keys...)), failure("assert_error", "repeated_map_key_reason"), r.at(e.Pos()))
	}
	return collMapNew(r, m, d, s, e.Pos())
}

// collMapAssign is m[k] = v, and += and the like: the cell gets the dictionary with
// that entry (:317-331). It needs the full permission, which nobody has to nil.
func collMapAssign(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	r.site = "assignment_error"
	x, value, ok := collStored(r, st)
	if !ok {
		return
	}
	m, ok := collMapAt(r, x.X, s)
	if !ok {
		return
	}
	key, k := m.keyAt(r, x.Index, s)
	if r.err != nil {
		return
	}
	s = m.comparable(r, key, s, x.Index.Pos())
	v := m.elem.term(r, tyInto(r, value, m.elem.t, s), value.Pos())
	if r.err != nil {
		return
	}
	at := r.at(st.Pos())
	h := heapStoreOf(r, s, at)
	d, _, _ := h.ReadTerm(m.cell)
	out, goals, _ := h.Write(m.cell, r.logic().DictPut(d, k, v))
	if !collMapDone(r, st.Pos()) {
		return
	}
	if s, ok = heapCheck(r, s, failure("assignment_error", "permission_error"), at, goals...); !ok {
		return
	}
	if s = heapSettled(r, heapPut(s, out), at); r.err == nil {
		next(s)
	}
}
