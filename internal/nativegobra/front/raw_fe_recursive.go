package front

import (
	"go/ast"
	"slices"
)

// Types that contain themselves. No walk over the values of such a type ends, and a stack
// overflow ends the program, so one is broken up as soon as it is complete: the
// declaration that closes the circle has feInvalid for its right side from then on.
//
// Gobra's rule (cyclicStructDef, TypeTyping.scala:247-283) is another one. It goes by the
// text: from a struct through fields that are a name, an array of a name or a struct, and
// also through an embedded pointer, where Go sees no circle. So an error is reported only
// if the type is endless and Gobra says so. If only one of the two holds, the file is
// refused.

// closes looks at a declaration whose right side was just read. A circle is complete when
// the last of its declarations is, so one of each circle is found here, before anything
// else can walk over it. An alias has no declaration of this kind; a circle of aliases
// alone is refused in aliased.
func (c *feCheck) closes(d *feDecl) {
	holds, inStruct := feHolds(d.Under, d, map[*feDecl]bool{})
	if !holds {
		if !feIsStruct(d) && feMadeOf(d.Under, d, map[*feDecl]bool{}) {
			c.endless[d] = true
			d.Under = feInvalid
			c.refuse(d.Name.Pos(), "type %s is made of itself through a mathematical type", d.Name.Name)
		}
		return
	}
	c.endless[d] = true
	d.Under = feInvalid
	if !inStruct { // no struct will have the error
		c.refuse(d.Name.Pos(), "type %s is made of itself and of no struct", d.Name.Name)
	}
}

// feHolds reports whether a value of type t has one of the declared type d in it, and
// whether a struct is on the way. Pointers, slices, maps, functions, channels, interfaces
// and the mathematical types end the search.
func feHolds(t *feType, d *feDecl, seen map[*feDecl]bool) (holds, inStruct bool) {
	if t = feSingle(t); t == nil {
		return false, false
	}
	switch t.Kind {
	case "named":
		if t.Decl == d {
			return true, false
		}
		if seen[t.Decl] {
			return false, false
		}
		seen[t.Decl] = true
		return feHolds(t.Decl.Under, d, seen)
	case "array":
		return feHolds(t.Elem, d, seen)
	case "struct":
		for _, f := range t.Fields {
			if holds, _ := feHolds(f.Type, d, seen); holds {
				return true, true
			}
		}
	}
	return false, false
}

// feMadeOf is feHolds with the way through the mathematical types open. A value of such a
// type has an end, as a sequence may be empty, but the walks that look for its sort or for
// what == means on it go from the type to its parts and have none (findings P21 and S1).
// They stop at an ADT. absComparableType goes into a struct for which absHead gives parts:
// not a ghost struct, and no field ghost or embedded. In a declared struct a field of a
// mathematical type that is not ghost is a type error (GhostTyping.scala:169), so nothing
// is lowered, and the error must not become a refusal: the search stops there. In a struct
// without a name inside a ghost type it is legal. What Gobra says of the types that are
// refused is not known, and no upstream file has one.
func feMadeOf(t *feType, d *feDecl, seen map[*feDecl]bool) bool {
	if t = feSingle(t); t == nil {
		return false
	}
	switch t.Kind {
	case "named":
		if t.Decl == d {
			return true
		}
		if seen[t.Decl] {
			return false
		}
		seen[t.Decl] = true
		return !feIsStruct(t.Decl) && feMadeOf(t.Decl.Under, d, seen)
	case "struct":
		if t.Ghost || slices.ContainsFunc(t.Fields, func(f feFieldType) bool { return f.Ghost || f.Embedded }) {
			return false
		}
		return slices.ContainsFunc(t.Fields, func(f feFieldType) bool { return feMadeOf(f.Type, d, seen) })
	case "array", "seq", "set", "mset", "option":
		return feMadeOf(t.Elem, d, seen)
	case "dict":
		return feMadeOf(t.Key, d, seen) || feMadeOf(t.Elem, d, seen)
	}
	return false
}

// feIsStruct reports whether what a declaration has on its right side is a struct itself.
func feIsStruct(d *feDecl) bool {
	t := feSingle(d.Under)
	return t != nil && t.Kind == "struct"
}

// isEndless reports whether a value of type t has one of a type in c.endless in it.
func (c *feCheck) isEndless(t *feType, seen map[*feDecl]bool) bool {
	if t = feSingle(t); t == nil {
		return false
	}
	switch t.Kind {
	case "named":
		if c.endless[t.Decl] {
			return true
		}
		if seen[t.Decl] {
			return false
		}
		seen[t.Decl] = true
		return c.isEndless(t.Decl.Under, seen)
	case "array":
		return c.isEndless(t.Elem, seen)
	case "struct":
		for _, f := range t.Fields {
			if c.isEndless(f.Type, seen) {
				return true
			}
		}
	}
	return false
}

// finite is the rule for one struct type: error(t, "invalid recursive struct", ..) at
// TypeTyping.scala:120, which is at the word struct. It is false after an error or a
// refusal.
func (c *feCheck) finite(x *ast.StructType) bool {
	endless := c.isEndless(c.typeOf(x), map[*feDecl]bool{})
	switch gobra := (&feCircles{c: c}).in(x); {
	case (&feCircles{c: c, embedded: true}).in(x):
		// structMemberSet, which is asked first, goes on for ever (gobra/issue/42).
		c.refuse(x.Pos(), "a struct that is embedded in itself")
	case endless && gobra:
		c.report(x.Pos(), "invalid recursive struct")
		for _, d := range c.f.file.Decls {
			if _, fn := d.(*ast.FuncDecl); fn {
				c.refuse(x.Pos(), "a recursive struct in a file with functions")
			}
		}
	case endless:
		c.refuse(x.Pos(), "a recursive struct that Gobra does not find")
	case gobra:
		c.refuse(x.Pos(), "a struct that is recursive for Gobra and not for Go")
	default:
		return true
	}
	return false
}

// feCircles follows Gobra's rule from a struct. With embedded set it follows embedded
// fields only, as the search for promoted members does.
type feCircles struct {
	c        *feCheck
	embedded bool
	active   map[*feEntity]bool // the names on the way here; false once a name is done
	names    map[string]*feEntity
}

// in reports whether some way from x comes to a name twice.
func (w *feCircles) in(x *ast.StructType) bool {
	for _, f := range x.Fields.List {
		e, embeds := feUnparen(f.Type), len(f.Names) == 0
		if w.embedded && !embeds {
			continue
		}
		if p, ok := e.(*ast.StarExpr); ok && embeds {
			e = feUnparen(p.X)
		}
		if a, ok := e.(*ast.ArrayType); ok && a.Len != nil {
			if _, name := feUnparen(a.Elt).(*ast.Ident); name {
				e = feUnparen(a.Elt)
			}
		}
		switch e := e.(type) {
		case *ast.StructType:
			if w.in(e) {
				return true
			}
		case *ast.Ident:
			if w.name(e) {
				return true
			}
		}
		// A type of another package cannot refer back to this one.
	}
	return false
}

func (w *feCircles) name(id *ast.Ident) bool {
	n := w.c.uses[id]
	s := w.c.structOf(n)
	if s == nil {
		return false
	}
	if active, met := w.active[n]; met {
		return active
	}
	if w.active == nil {
		w.active, w.names = map[*feEntity]bool{}, map[string]*feEntity{}
	}
	if had := w.names[id.Name]; had != nil && had != n {
		// Upstream compares names alone, also those of two packages.
		w.c.refuse(id.Pos(), "two types named %s in one struct", id.Name)
	}
	w.names[id.Name] = n
	w.active[n] = true
	found := w.in(s)
	w.active[n] = false
	return found
}

// structOf is the struct that a type name stands for by its text, through other names and
// aliases, or nil. A ghost struct is none here, as in Gobra's rule.
func (c *feCheck) structOf(n *feEntity) *ast.StructType {
	for seen := map[*feEntity]bool{}; n != nil && n.decl != nil && !seen[n]; {
		seen[n] = true
		switch x := feUnparen(n.decl.Type).(type) {
		case *ast.StructType:
			return x
		case *ast.Ident:
			n = c.uses[x]
		case *ast.SelectorExpr:
			n = c.uses[x.Sel]
		default:
			return nil
		}
	}
	return nil
}
