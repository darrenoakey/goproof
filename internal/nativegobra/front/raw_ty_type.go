package front

import (
	"go/ast"
	"math/big"
)

// Typing of Go's own types, lane types. Written against the dispatch of
// lane/frontend (raw_fe_walk.go at c46341e): a handler runs only once every
// child of its node has a type, and never when a child is feInvalid or
// feUnknown. So a handler that sees a child it cannot read refuses; it never
// gives a type to what it has not checked. The rule of each key is upstream's,
// with the line it comes from; docs/parity-lanes/types/RULES.md lists them.
// Not compiled.
//
// This file: type expressions. typeExpr types the children and then asks for
// feTypes[feTypeKey]. A type that the core types itself (a name, a struct, a
// ghost struct) never comes here; see REQUESTS.md for type:struct and sel.

func init() {
	feAddTyping("types", feTyping{
		Types: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// *ast.ArrayType with a length. TypeTyping.scala:41-46, 170-173.
			"type:array": tyArrayType,
			// *ast.ArrayType without one, and *ast.Ellipsis. TypeTyping.scala:48-49, 175-176.
			"type:slice":    tySliceType,
			"type:variadic": tyVariadicType,
			"type:pointer":  tyPointerType,
			"type:gpointer": tyGhostPointerType,
			"type:map":      tyMapType,
			"type:func":     tyFuncType,
		},
	})
}

// tyChild reads the type of a child that must be a type, as typeExpr has
// recorded it. feBad means the child was not typed, which the dispatcher
// should have prevented; it is a refusal, never a pass.
func tyChild(c *feCheck, e ast.Expr) *feType {
	t := c.typeOf(e)
	if feBad(t) {
		c.refuse(e.Pos(), "its type was not inferred")
		return feUnknown
	}
	return t
}

// tyArrayType is [N]T. N must be a constant integer and not negative; zero is
// allowed. TypeTyping.scala:41-46:
//
//	intConstantEval(len) match {
//	  case None       => error(n, s"expected constant array length, but got $len")
//	  case Some(v)    => error(len, s"array length should be positive, but got $v", v < 0)
//	}
//
// typeSymbType gives ArrayT(v, typeSymbType(elem)), TypeTyping.scala:170-173.
func tyArrayType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.ArrayType)
	elem := tyChild(c, x.Elt)
	if elem == feUnknown {
		return feUnknown
	}
	n := feConstInt(c, sc, x.Len)
	switch {
	case n == nil:
		c.report(x.Pos(), "expected constant array length, but got %s", x.Len)
		return feInvalid
	case n.Sign() < 0:
		c.report(x.Len.Pos(), "array length should be positive, but got %s", n)
		return feInvalid
	}
	return &feType{Kind: "array", Len: n, Elem: elem}
}

// tySliceType is []T. TypeTyping.scala:49, 175.
func tySliceType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.ArrayType)
	if elem := tyChild(c, x.Elt); elem == feUnknown {
		return feUnknown
	} else {
		return &feType{Kind: "slice", Elem: elem}
	}
}

// tyVariadicType is ...T, which only a parameter may have. TypeTyping.scala:48, 176.
func tyVariadicType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.Ellipsis)
	if elem := tyChild(c, x.Elt); elem == feUnknown {
		return feUnknown
	} else {
		return &feType{Kind: "variadic", Elem: elem}
	}
}

// tyPointerType is *T. `*T` is always an actual pointer; a ghost pointer is
// gpointer[T]. TypeTyping.scala:202-205.
func tyPointerType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.StarExpr)
	if elem := tyChild(c, x.X); elem == feUnknown {
		return feUnknown
	} else {
		return &feType{Kind: "pointer", Elem: elem}
	}
}

// tyGhostPointerType is gpointer[T], also as the receiver of a method.
// GhostTypeTyping.scala:27, 51, 54. Where it may stand is the ghost separation's.
func tyGhostPointerType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*feForm)
	if len(x.Args) != 1 {
		c.refuse(x.Pos(), "gpointer with %d types", len(x.Args))
		return feUnknown
	}
	elem := tyChild(c, x.Args[0])
	if elem == feUnknown {
		return feUnknown
	}
	return &feType{Kind: "gpointer", Elem: elem}
}

// tyMapType is map[K]V. K must be comparable and not a ghost struct with
// ghost fields. TypeTyping.scala:57-60:
//
//	error(n, s"map key $key is not comparable", !comparableType(typeSymbType(key))) ++
//	error(n, s"map key $key can neither be a ghost struct nor contain ghost fields", isStructTypeWithGhostFields(...))
//
// and TypeTyping.scala:179: MapT(typeSymbType(key), typeSymbType(elem)).
func tyMapType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.MapType)
	key, value := tyChild(c, x.Key), tyChild(c, x.Value)
	if key == feUnknown || value == feUnknown {
		return feUnknown
	}
	// The two rules on the key read its type through its name. While collect runs in
	// source order a type declared further down is not known yet, and passes for
	// comparable (review T9); tyResolve then runs the rules later. In a signature or
	// a body every type is known, and the map type is invalid at once, so that what
	// uses the variable is silent, as upstream (review T46).
	t := &feType{Kind: "gomap", Key: key, Elem: value}
	if tyKnown(key, map[*feType]bool{}) && !tyMapKey(c, x, t) {
		return feInvalid
	}
	return t
}

// tyKnown reports whether every type that comparable and tyGhostFields look at below
// t is declared by now.
func tyKnown(t *feType, seen map[*feType]bool) bool {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) {
		return false
	}
	if seen[u] {
		return true
	}
	seen[u] = true
	if feIsPointer(u) || u.Kind == "array" {
		return tyKnown(u.Elem, seen)
	}
	for _, f := range u.Fields {
		if !tyKnown(f.Type, seen) {
			return false
		}
	}
	return true
}

// tyGhostFields is isStructTypeWithGhostFields, TypeTyping.scala:123-136: a struct
// with a member that is declared ghost, or whose type is again such a struct. The
// members are those of structMemberSet, so an embedded *B counts for what B has. A
// ghost struct counts by its fields only: they are ghost if declared so
// (NameResolution.scala:77-80), and a ghost type as a key is the ghost separation's
// to report (review T22).
func tyGhostFields(t *feType) bool {
	return tyGhostMembers(t, map[*feType]bool{})
}

func tyGhostMembers(t *feType, seen map[*feType]bool) bool {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || u.Kind != "struct" || seen[u] {
		return false
	}
	seen[u] = true
	for _, f := range u.Fields {
		in := feSingle(f.Type)
		if f.Embedded && in != nil && feIsPointer(in) {
			in = in.Elem
		}
		if f.Ghost || tyGhostMembers(in, seen) {
			return true
		}
	}
	return false
}

// tyFuncType is func(params) results. TypeTyping.scala:193:
// FunctionT(args map miscType, miscType(r)). feType keeps one result in Elem
// and several in a tuple, as the core's signature does (raw_fe_check.go).
func tyFuncType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.FuncType)
	t := &feType{Kind: "func"}
	ok := true
	read := func(l *ast.FieldList) (out []*feType) {
		if l == nil {
			return nil
		}
		for _, f := range l.List {
			ft := tyChild(c, f.Type)
			ok = ok && ft != feUnknown
			for range max(1, len(f.Names)) {
				out = append(out, ft)
			}
		}
		return out
	}
	t.Args = read(x.Params)
	if rs := read(x.Results); len(rs) == 1 {
		t.Elem = rs[0]
	} else {
		t.Elem = &feType{Kind: "tuple", Args: rs}
	}
	if !ok {
		return feUnknown
	}
	return t
}

// tyIntBounds is the range of a sized integer kind, as TypeBounds. A negative
// width is signed: -2^(w-1) .. 2^(w-1)-1; a positive one is unsigned: 0 ..
// 2^w-1. int and uint have 64 bits (no --int32), as feIntBits says. The untyped
// integer is not in feIntBits and has no bounds.
func tyIntBounds(kind string) (lo, hi *big.Int, bounded bool) {
	bits, ok := feIntBits[feCanonical(kind)]
	if !ok {
		return nil, nil, false
	}
	if bits >= 0 {
		return big.NewInt(0), new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits)), big.NewInt(1)), true
	}
	w := uint(-bits - 1)
	hi = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), w), big.NewInt(1))
	return new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), w)), hi, true
}

// tyWithin is intValInBounds, Assignability.scala:289-296: a bounded kind
// checks lower <= v <= upper, the unbounded one is always within.
func tyWithin(v *big.Int, t *feType) bool {
	if u := feUnder(t); feIsInt(u) {
		lo, hi, bounded := tyIntBounds(u.Kind)
		return !bounded || lo.Cmp(v) <= 0 && v.Cmp(hi) <= 0
	}
	return false
}
