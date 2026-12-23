package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Elements of collections, lane collections. Not compiled.
//
// The term of a collection has terms as elements, and an element read from it is a
// value of the executor again, in the form that its lane gives it: a pointer is a
// heapPointer, a struct a tyStruct. collPart (raw_coll_gomap.go) goes both ways for
// structs, pointers, interfaces, slices and maps; collItemOf adds the rest.

// collPlain reports whether a value of type t is what collOperand and collOut take and
// give: a number, a Boolean, a string or a collection.
func collPlain(t *feType) bool {
	if feBad(feSingle(t)) {
		return false
	}
	switch u := feUnder(feSingle(t)); u.Kind {
	case "struct", "array", "pointer", "gpointer", "interface", "slice", "ghostslice", "gomap", "adt", "domain":
		return false
	default:
		return collSort(u) != nil || collOf(u) != nil
	}
}

// collItemOf is how the elements of type t are kept. It stops the run for a type whose
// values are not all the terms of one sort, such as an array, whose length is not known
// of a term. Numbers have the sort Int without a range, as in Gobra (IntEncoding.scala).
func collItemOf(r *jumpRun, t *feType, at token.Pos) (collPart, bool) {
	if collPlain(t) {
		sort := collSortIn(r, t, at)
		return collPart{t: t, sort: sort, give: func(x *logic.Term) any { return collOut(r, x) }}, sort != nil
	}
	if !feBad(feSingle(t)) {
		switch feUnder(feSingle(t)).Kind {
		case "adt", "domain":
			sort := thSort(r, t)
			if sort == nil {
				r.stop(unsupported(r.at(at), "a collection with elements of type %s", t))
				return collPart{}, false
			}
			return collPart{t: t, sort: sort, give: func(x *logic.Term) any { return thData{x} }}, r.err == nil
		}
	}
	return collPartOf(r, t, at)
}

// collSortIn is the sort of the values of type t, where t may be a collection of
// anything that collItemOf knows. nil stops the run. collSort is the same for types that
// need no datatype.
func collSortIn(r *jumpRun, t *feType, at token.Pos) *logic.Sort {
	c := collOf(feSingle(t))
	if c == nil {
		if collPlain(t) {
			return collSort(feSingle(t))
		}
		p, ok := collItemOf(r, t, at)
		if !ok {
			return nil
		}
		return p.sort
	}
	elem := collSortIn(r, c.Elem, at)
	if elem == nil {
		return nil
	}
	switch c.Kind {
	case collSeq:
		return logic.SeqOf(elem)
	case collSet:
		return logic.SetOf(elem)
	case collMset:
		return logic.MultisetOf(elem)
	case collOption:
		return logic.OptionOf(elem)
	}
	key := collSortIn(r, c.Key, at)
	if key == nil {
		return nil
	}
	return logic.DictOf(key, elem)
}

// collItem is the term of e, an element of type t. With convert e is converted to t
// where the forms differ, such as a pointer in a set of interfaces. Gobra does so in
// literals, for the left side of elem and for the key of a lookup (Desugar.scala:2617,
// 3232, 4648), and not for #, for some(..) or in an update (4656-4677): there a
// difference is refused.
func (r *jumpRun) collItem(e ast.Expr, t *feType, convert bool, s jumpState) *logic.Term {
	if collPlain(t) {
		return r.collOperand(e, s)
	}
	p, ok := collItemOf(r, t, e.Pos())
	if !ok {
		return nil
	}
	if !convert && !tyChecker(r).fits(e, t) {
		r.stop(unsupported(r.at(e.Pos()), "an element of type %s for one of type %s, which Gobra does not convert", feTypeOf(r, e), t))
		return nil
	}
	return p.term(r, tyInto(r, e, t, s), e.Pos())
}

// collItemValue is collBuilt for an expression that gives an element of type t.
func collItemValue(r *jumpRun, e ast.Expr, t *feType, build func() *logic.Term) any {
	if collPlain(t) {
		return collBuilt(r, e, build)
	}
	p, ok := collItemOf(r, t, e.Pos())
	if !ok {
		return nil
	}
	x := build()
	if !collMapDone(r, e.Pos()) {
		return nil
	}
	if x == nil || !x.Sort().Equal(p.sort) {
		r.stop(unsupported(r.at(e.Pos()), "an element of type %s in another form", t))
		return nil
	}
	return p.value(r, x)
}

// collElemOf is the type of the elements of e, a collection or an array.
func collElemOf(r *jumpRun, e ast.Expr) *feType {
	t := collChecked(r, e)
	if t == nil || feUnder(t).Elem == nil {
		r.stop(unsupported(r.at(e.Pos()), "the elements of something that is not a collection"))
		return feUnknown
	}
	return feUnder(t).Elem
}

// collKeyOf is the type of the keys of e, a dictionary.
func collKeyOf(r *jumpRun, e ast.Expr) *feType {
	c := collOf(collChecked(r, e))
	if c == nil || c.Kind != collDict {
		r.stop(unsupported(r.at(e.Pos()), "the keys of something that is not a dictionary"))
		return feUnknown
	}
	return c.Key
}

// collDefaultOf is the term of the default value of an element of type t.
func (r *jumpRun) collDefaultOf(t *feType, sort *logic.Sort, at token.Pos) *logic.Term {
	if collPlain(t) && feUnder(feSingle(t)).Kind != "string" {
		return r.collDefault(sort, at)
	}
	p, ok := collItemOf(r, t, at)
	if !ok {
		return nil
	}
	return p.term(r, tyZeroOf(r, t), at)
}

// collLosesType reports whether a collection of type t has, inside a struct, a slice or
// an array, a pointer or a slice that has a sort of its own in Gobra and not here
// (review P28): one to a struct or an array (SharedStructComponentImpl.scala:119-130,
// SharedArrayComponentImpl.scala:61-71), and a slice of these (SliceEncoding.scala:46-48).
// A quantifier over such collections would also speak of those with pointers to other
// types, so collFreshValue makes a constant that no quantifier may bind. thLosesType sees
// the other cases; this can go when it looks into structs and slices (REQUESTS.md 18).
func collLosesType(c *feCheck, t *feType) bool {
	if feBad(feSingle(t)) {
		return true
	}
	switch u := feUnder(feSingle(t)); u.Kind {
	case collSeq, collSet, collMset, collOption:
		return collLosesType(c, u.Elem)
	case collDict:
		return collLosesType(c, u.Key) || collLosesType(c, u.Elem)
	case "struct":
		for _, f := range u.Fields {
			if thLosesType(c, f.Type, map[*thAdt]bool{}) || collLosesType(c, f.Type) {
				return true
			}
		}
	case "slice", "ghostslice":
		e := feUnder(feSingle(u.Elem))
		return feBad(e) || e.Kind == "struct" || e.Kind == "array"
	case "array":
		return true
	}
	return false
}
