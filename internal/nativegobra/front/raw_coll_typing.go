package front

import (
	"go/ast"
	"go/token"
	"strconv"
)

// Typing of the collection operations, lane collections. Written against the
// feTyping registry (raw_fe_registry.go) and the parser's shapes (raw_fe_expr.go,
// raw_fe_parse.go) of lane/frontend, and the rules of
// docs/parity-lanes/collections/OPERATIONS.md. Not compiled.
//
// Gobra's order in every handler: the registry runs it only once every child
// of the node has a type; if a child is invalid the parent says nothing, for
// the child has reported. A message is Gobra's text. A construct that has no
// rule here is refused, never accepted.
//
// The names this file uses are the checker's own (raw_fe_check.go,
// raw_fe_constant.go, raw_fe_control.go): c.report, c.refuse, c.typeOf, feBad,
// c.pure(e, strong) and feConstInt. The walk runs a handler only once every
// child of the node has a type, with the children's types recorded.
//
// Keys: the walk looks up stem:kind before stem, kind being the underlying
// Kind of the first typed child (raw_fe_walk.go, rule). So a handler is
// registered under both, the specific one first in the map's comments.

func init() {
	feAddTyping("collections", feTyping{
		// feForm{Op: "seq"|"set"|"mset"|"option", Args: [T]},
		// feForm{Op: "dict", Args: [K, V]}.
		Types: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			"type:seq":    collType(collSeq),
			"type:set":    collType(collSet),
			"type:mset":   collType(collMset),
			"type:option": collType(collOption),
			"type:dict":   collDictType,
		},
		Exprs: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// *ast.CompositeLit with Type the collection type form.
			"lit:seq":  collLit(collSeq),
			"lit:set":  collLit(collSet),
			"lit:mset": collLit(collMset),
			"lit:dict": collDictLit,
			// feForm{Op: "seq range", Args: [lo, hi]}.
			"form:seq range":  collRange(collSeq),
			"form:set range":  collRange(collSet),
			"form:mset range": collRange(collMset),
			// Two-argument feBinaries: feForm{Op, Args: [l, r]}.
			"bin:elem":         collElem,
			"bin:#":            collMultiplicity,
			"bin:union":        collUnordered(collUnion),
			"bin:intersection": collUnordered(collIntersection),
			"bin:setminus":     collUnordered(collSetminus),
			"bin:subset":       collUnordered(collSubset),
			"bin:++":           collAppend,
			"bin:==:seq":       collEquals(token.EQL),
			"bin:==:set":       collEquals(token.EQL),
			"bin:==:mset":      collEquals(token.EQL),
			"bin:==:dict":      collEquals(token.EQL),
			"bin:==:option":    collEquals(token.EQL),
			"bin:!=:seq":       collEquals(token.NEQ),
			"bin:!=:set":       collEquals(token.NEQ),
			"bin:!=:mset":      collEquals(token.NEQ),
			"bin:!=:dict":      collEquals(token.NEQ),
			"bin:!=:option":    collEquals(token.NEQ),
			// *ast.IndexExpr on a sequence or a dict.
			"index:seq":  collSeqIndex,
			"index:dict": collDictIndex,
			// *ast.SliceExpr on a sequence.
			"slice:seq": collSeqSlice,
			// feForm{Op: "update", Args: [x, i, v, j, w, ...]}.
			"form:update": collSeqUpdate,
			// *ast.CallExpr of len. call:len itself is lane/types'; the walk
			// looks these up first, and that lane answers for the rest.
			"call:len:seq":  collLen,
			"call:len:set":  collLen,
			"call:len:mset": collLen,
			"call:len:dict": collLen,
			// feForm{Op: "to seq"|"to set"|"to mset"|"to dict", Args: [x]}.
			"form:to seq":  collConversion(collSeq),
			"form:to set":  collConversion(collSet),
			"form:to mset": collConversion(collMset),
			"form:to dict": collConversion(collDict),
			// feForm{Op: "none", Args: [T]}, {Op: "some"|"get", Args: [x]}.
			"form:none": collNone,
			"form:some": collSome,
			"form:get":  collGet,
			// feForm{Op: "domain of"|"range of", Args: [m]}
			"form:domain of": collMapView(collDictKeys),
			"form:range of":  collMapView(collDictValues),
		},
	})
}

// collMapView types domain(m) and range(m): PMapKeys and PMapValues
// (GhostExprTyping.scala:236-243, 362-366). The operand is a dict or a Go
// map; the result is a set of its keys or of its values.
func collMapView(which int) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		f := feUnparen(e).(*feForm)
		if len(f.Args) != 1 {
			c.refuse(e.Pos(), "a map view outside what is modelled")
			return feUnknown
		}
		m := collChild(c, sc, f.Args[0])
		if m == nil {
			return feInvalid
		}
		u := feUnder(feSingle(m))
		if u == nil || (u.Kind != collDict && u.Kind != "gomap") {
			c.report(f.Args[0].Pos(), "expected a map, but got %s", m)
			return feInvalid
		}
		if which == collDictKeys {
			return &feType{Kind: collSet, Elem: u.Key}
		}
		return &feType{Kind: collSet, Elem: u.Elem}
	}
}

const (
	collUnion = iota
	collIntersection
	collSetminus
	collSubset
	collDictKeys
	collDictValues
)

// collChild types one operand and returns nil when it is invalid or unknown,
// so that the parent stays silent.
func collChild(c *feCheck, sc *feScope, e ast.Expr) *feType {
	if e == nil {
		return nil
	}
	t := c.typeOf(e)
	if feBad(t) {
		return nil
	}
	return t
}

// collForm is the feForm with the expected Op, or a refusal.
func collForm(c *feCheck, e ast.Expr, op string, args int) (*feForm, *feType) {
	f, ok := feUnparen(e).(*feForm)
	if !ok || f.Op != op || args >= 0 && len(f.Args) != args {
		c.refuse(e.Pos(), "%s outside what is modelled", op)
		return nil, feUnknown
	}
	return f, nil
}

// collType types seq[T], set[T], mset[T] and option[T].
func collType(kind string) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		f, bad := collForm(c, e, kind, 1)
		if bad != nil {
			return bad
		}
		elem := collChild(c, sc, f.Args[0])
		if elem == nil {
			return feInvalid
		}
		return &feType{Kind: kind, Elem: elem}
	}
}

func collDictType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, collDict, 2)
	if bad != nil {
		return bad
	}
	key := collChild(c, sc, f.Args[0])
	value := collChild(c, sc, f.Args[1])
	if key == nil || value == nil {
		return feInvalid
	}
	return &feType{Kind: collDict, Key: key, Elem: value}
}

// collLit types seq[T]{..}, set[T]{..} and mset[T]{..}, by
// Assignability.scala:255-277 (compositeLitAssignableTo):
//
//	seq[T]   keys constant, disjoint, non-negative; elements assignable to T.
//	         An unkeyed element has the index of its position
//	         (keyElementIndices), so `seq[int]{1:42, 12}` overlaps at 1 and is
//	         "found overlapping keys". Mixed keys are allowed.
//	set[T]   no keys; elements assignable.
//	mset[T]  no keys; elements assignable.
//
// Gobra reports each of these at the literal (the rule is the literal's), so
// one error on the literal's line and nothing at an element.
//
// The literal's type is the one the checker recorded for it, c.typeOf(l): a
// literal nested in another has no Type of its own (seq[seq[int]]{{1}}; review
// T43), and the walk records the element's type for it.
func collLit(kind string) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		l, ok := feUnparen(e).(*ast.CompositeLit)
		if !ok {
			c.refuse(e.Pos(), "%s literal outside what is modelled", kind)
			return feUnknown
		}
		base := collChild(c, sc, e)
		if base == nil {
			return feInvalid
		}
		ct := collOf(base)
		if ct == nil || ct.Kind != kind {
			c.refuse(e.Pos(), "%s literal outside what is modelled", kind)
			return feUnknown
		}
		elem := ct.Elem
		if kind == collSeq {
			seen := make(map[string]bool, len(l.Elts))
			for n, item := range l.Elts {
				kv, keyed := item.(*ast.KeyValueExpr)
				index := feNum(n) // an unkeyed element sits at its position
				if keyed {
					// areAllKeysConstant (Assignability.scala): every key has a
					// constant value, "expected integers as keys in the literal".
					// Upstream asks nothing of the key's type: a constant of a
					// named integer type is a key.
					index = feConstInt(c, sc, kv.Key)
					if index == nil {
						c.report(l.Pos(), "expected integers as keys in the literal")
						return feInvalid
					}
					// areAllKeysNonNegative
					if index.Sign() < 0 {
						c.report(l.Pos(), "found negative keys")
						return feInvalid
					}
				}
				if seen[index.String()] { // areAllKeysDisjoint
					c.report(l.Pos(), "found overlapping keys")
					return feInvalid
				}
				seen[index.String()] = true
			}
			for _, item := range l.Elts {
				var value ast.Expr = item
				if kv, ok := item.(*ast.KeyValueExpr); ok {
					value = kv.Value
				}
				vt := collChild(c, sc, value)
				if vt == nil {
					return feInvalid
				}
				if !feAssignable(vt, elem) {
					c.report(l.Pos(), "%s is not assignable to %s", vt, elem)
					return feInvalid
				}
			}
			return base
		}
		// A set or a multiset: areNoElementsKeyed, then the elements.
		for _, item := range l.Elts {
			if _, ok := item.(*ast.KeyValueExpr); ok {
				c.report(l.Pos(), "%s literals cannot have keys", kind)
				return feInvalid
			}
			vt := collChild(c, sc, item)
			if vt == nil {
				return feInvalid
			}
			if !feAssignable(vt, elem) {
				c.report(l.Pos(), "%s is not assignable to %s", vt, elem)
				return feInvalid
			}
		}
		return base
	}
}

// collDictLit types dict[K]V{..} (Assignability.scala:270-275): every element
// keyed, keys assignable to K, values to V, and no constant key twice ("key
// appears twice in map literal"). Reported at the literal.
func collDictLit(c *feCheck, sc *feScope, e ast.Expr) *feType {
	l, ok := feUnparen(e).(*ast.CompositeLit)
	if !ok {
		c.refuse(e.Pos(), "dictionary literal outside what is modelled")
		return feUnknown
	}
	// The recorded type, as for every literal (review T43).
	base := collChild(c, sc, e)
	if base == nil {
		return feInvalid
	}
	ct := collOf(base)
	if ct == nil || ct.Kind != collDict {
		c.refuse(e.Pos(), "dictionary literal outside what is modelled")
		return feUnknown
	}
	seen := make(map[string]bool, len(l.Elts))
	for _, item := range l.Elts {
		kv, keyed := item.(*ast.KeyValueExpr)
		if !keyed {
			c.report(l.Pos(), "dictionary literal elements must be keyed")
			return feInvalid
		}
		kt := collChild(c, sc, kv.Key)
		vt := collChild(c, sc, kv.Value)
		if kt == nil || vt == nil {
			return feInvalid
		}
		if !feAssignable(kt, ct.Key) {
			c.report(l.Pos(), "%s is not assignable to %s", kt, ct.Key)
			return feInvalid
		}
		if !feAssignable(vt, ct.Elem) {
			c.report(l.Pos(), "%s is not assignable to %s", vt, ct.Elem)
			return feInvalid
		}
		// areAllConstantKeysDifferent, for the key types Gobra evaluates.
		if k := collConstKey(c, sc, kv.Key, ct.Key); k != "" {
			if seen[k] {
				c.report(l.Pos(), "key appears twice in map literal")
				return feInvalid
			}
			seen[k] = true
		}
	}
	return base
}

// collConstKey is the value of a constant key of an integer, Boolean or
// string key type, as a comparable string, or "" when it is not constant
// (areAllConstantKeysDifferent evaluates only those). A plain name is not evaluated,
// even if it names a constant: constVal (Assignability.scala:332-335) sees only a
// PExpCompositeVal, and a name is a PIdentifierKey (review T56). true and false are
// names for this parser and literals upstream (T53).
func collConstKey(c *feCheck, sc *feScope, e ast.Expr, key *feType) string {
	if id, ok := e.(*ast.Ident); ok && id.Name != "true" && id.Name != "false" {
		return ""
	}
	u := feUnder(key)
	if u == nil {
		return ""
	}
	if v := feConstInt(c, sc, e); v != nil && collInt(u) {
		return "int:" + v.String()
	}
	if b, ok := c.constBool(e); ok && u.Kind == "bool" {
		return "bool:" + strconv.FormatBool(b)
	}
	if sv, ok := c.constString(e); ok && u.Kind == "string" {
		return "string:" + sv
	}
	return ""
}

// collRange types seq[a..b], set[a..b] and mset[a..b]: two integers, an
// element type of the untyped integer, and no relation between the bounds.
func collRange(kind string) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		f, bad := collForm(c, e, kind+" range", 2)
		if bad != nil {
			return bad
		}
		lo := collChild(c, sc, f.Args[0])
		hi := collChild(c, sc, f.Args[1])
		if lo == nil || hi == nil {
			return feInvalid
		}
		if !collInt(lo) {
			c.report(f.Args[0].Pos(), "expected an integer, but got %s", lo)
			return feInvalid
		}
		if !collInt(hi) {
			c.report(f.Args[1].Pos(), "expected an integer, but got %s", hi)
			return feInvalid
		}
		return &feType{Kind: kind, Elem: collUntypedInt}
	}
}

// collElem types x elem s: ghostComparableTypes(x, s.elem) for a sequence, a
// set or a multiset (GhostExprTyping.scala:165-173). A dictionary passes
// Gobra's typing but has no desugaring: refused here.
func collElem(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "elem", 2)
	if bad != nil {
		return bad
	}
	left := collChild(c, sc, f.Args[0])
	right := collChild(c, sc, f.Args[1])
	if left == nil || right == nil {
		return feInvalid
	}
	// GhostExprTyping.scala:166-180. A dict is a GhostCollectionType, so it
	// takes the FIRST case and compares with t.elem, its value type; only a
	// Go map (MapT) uses the key (review T41). An ADT checks nothing.
	u := feUnder(right)
	switch {
	case u == nil:
		return feInvalid
	case u.Kind == "adt":
		return &feType{Kind: "bool"} // typed; its lowering is the ADT's owner
	case u.Kind == "gomap":
		if !feGhostComparable(left, u.Key) {
			c.report(e.Pos(), "%s is not comparable in ghost with %s", left, u.Key)
			return feInvalid
		}
	case u.Kind == collDict:
		if !feGhostComparable(left, u.Elem) {
			c.report(e.Pos(), "%s is not comparable in ghost with %s", left, u.Elem)
			return feInvalid
		}
	case u.Kind == collSeq || u.Kind == collSet || u.Kind == collMset:
		if !feGhostComparable(left, u.Elem) {
			c.report(e.Pos(), "%s is not comparable in ghost with %s", left, u.Elem)
			return feInvalid
		}
	default:
		c.report(f.Args[1].Pos(), "expected a ghost collection, but got %s", right)
		return feInvalid
	}
	return &feType{Kind: "bool"}
}

// collMultiplicity types x # m: comparableTypes, so an actual value may be
// counted in a ghost collection (GhostExprTyping.scala:174-180).
func collMultiplicity(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "#", 2)
	if bad != nil {
		return bad
	}
	left := collChild(c, sc, f.Args[0])
	right := collChild(c, sc, f.Args[1])
	if left == nil || right == nil {
		return feInvalid
	}
	// GhostExprTyping.scala:176-181: comparableTypes(x, t.elem) for a ghost
	// collection; a Go map, a dict and an option are not one, and upstream
	// reports "expected a ghost collection" there. This lane refuses a dict
	// in the lowering only (T27a is typing; the meaning is not modelled).
	u := feUnder(right)
	if u == nil {
		return feInvalid
	}
	if u.Kind == collOption {
		c.report(f.Args[1].Pos(), "expected a ghost collection, but got %s", right)
		return feInvalid
	}
	var elem *feType
	switch u.Kind {
	case collSeq, collSet, collMset:
		elem = u.Elem
	case collDict, "gomap":
		c.refuse(e.Pos(), "multiplicity of a dictionary outside what is modelled")
		return feUnknown
	default:
		c.report(f.Args[1].Pos(), "expected a ghost collection, but got %s", right)
		return feInvalid
	}
	if !feComparable(left, elem) {
		c.report(e.Pos(), "%s is not comparable with %s", left, elem)
		return feInvalid
	}
	return collUntypedInt
}

// collUnordered types union, intersection, setminus and subset: two
// unordered collections that merge (GhostExprTyping.scala:197-206).
func collUnordered(op int) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		f := feUnparen(e).(*feForm)
		lt := collChild(c, sc, f.Args[0])
		rt := collChild(c, sc, f.Args[1])
		if lt == nil || rt == nil {
			return feInvalid
		}
		if !collIsUnordered(lt) {
			c.report(f.Args[0].Pos(), "expected an unordered collection, but got %s", lt)
			return feInvalid
		}
		if !collIsUnordered(rt) {
			c.report(f.Args[1].Pos(), "expected an unordered collection, but got %s", rt)
			return feInvalid
		}
		if collMerge(lt, rt) == nil {
			c.report(e.Pos(), "%s is not mergeable with %s", lt, rt)
			return feInvalid
		}
		// A dictionary operand is typed by Gobra but has no encoding.
		if collIs(lt, collDict) || collIs(rt, collDict) {
			c.refuse(e.Pos(), "%s of dictionaries outside what is modelled", f.Op)

			return feUnknown
		}
		if op == collSubset {
			return &feType{Kind: "bool"}
		}
		return lt
	}
}

// collAppend types xs ++ ys: two sequences that merge.
func collAppend(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "++", 2)
	if bad != nil {
		return bad
	}
	lt := collChild(c, sc, f.Args[0])
	rt := collChild(c, sc, f.Args[1])
	if lt == nil || rt == nil {
		return feInvalid
	}
	if !collIs(lt, collSeq) {
		c.report(f.Args[0].Pos(), "expected a sequence, but got %s", lt)
		return feInvalid
	}
	if !collIs(rt, collSeq) {
		c.report(f.Args[1].Pos(), "expected a sequence, but got %s", rt)
		return feInvalid
	}
	m := collMerge(lt, rt)
	if m == nil {
		c.report(e.Pos(), "%s is not mergeable with %s", lt, rt)
		return feInvalid
	}
	// ghostExprType: xs ++ ys has typeMerge(type(xs), type(ys)), not the left
	// one: seq[untyped] ++ seq[int] is seq[int].
	return m
}

// collEquals types xs == ys and xs != ys with a collection on one side:
// ghostComparableTypes, which is assignability of elements in one direction.
func collEquals(op token.Token) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		b := feUnparen(e).(*ast.BinaryExpr)
		lt := collChild(c, sc, b.X)
		rt := collChild(c, sc, b.Y)
		if lt == nil || rt == nil {
			return feInvalid
		}
		if collOf(lt) == nil && collOf(rt) == nil {
			c.refuse(e.Pos(), "equality outside what is modelled")
			return feUnknown
		}
		// ghostComparableTypes is assignableTo in either direction and nothing
		// more (Comparability.scala:31-40). This lane asked for a merge too,
		// which refused o == some(5) with o option[int]: option[integer] is
		// assignable to option[int] and the two do not merge (review T26).
		if !feGhostComparable(lt, rt) {
			c.report(e.Pos(), "%s is not comparable in ghost with %s", lt, rt)
			return feInvalid
		}
		return &feType{Kind: "bool"}
	}
}

// collSeqIndex types xs[i]: a sequence and an integer. The bound is not a
// typing rule; the lowering records it with r.defined.
func collSeqIndex(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.IndexExpr)
	base := collChild(c, sc, x.X)
	idx := collChild(c, sc, x.Index)
	if base == nil || idx == nil {
		return feInvalid
	}
	// T24: an index looks through a single (ExprTyping.scala:375,
	// Single(base)), so m[k][0] of a dict[int]seq[int] is typed. Here only:
	// len, elem, ++, the set operators, updates and slices do not, upstream.
	base = feSingle(base)
	ct := collOf(base)
	if ct == nil || ct.Kind != collSeq {
		c.report(e.Pos(), "%s index is not a proper index of %s", idx, base)
		return feInvalid
	}
	// T25: the index is an integer after its name is reduced (:374). feUnder
	// reduces the name; feSingle only unwraps a map lookup's single.
	if i := feUnder(feSingle(idx)); i == nil || !collInt(i) {
		c.report(x.Index.Pos(), "%s index is not a proper index of %s", idx, base)
		return feInvalid
	}
	return ct.Elem
}

func collDictIndex(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.IndexExpr)
	base := collChild(c, sc, x.X)
	idx := collChild(c, sc, x.Index)
	if base == nil || idx == nil {
		return feInvalid
	}
	base = feSingle(base) // T24, as for a sequence
	ct := collOf(base)
	if ct == nil || ct.Kind != collDict {
		c.report(e.Pos(), "%s index is not a proper index of %s", idx, base)
		return feInvalid
	}
	// ExprTyping.scala:413-421: the index as written, or its underlying type
	// (T25: a named key type).
	if !feAssignable(idx, ct.Key) && !feAssignable(feUnder(feSingle(idx)), ct.Key) {
		c.report(x.Index.Pos(), "%s is not assignable to map key of %s", idx, ct.Key)
		return feInvalid
	}
	return collDictIndexType(base)
}

// collSeqUpdate types xs[i := v, j := w]: clauses nest from the left
// (Desugar.scala:4657-4663); each index is an integer and each value is
// assignable to the element type.
func collSeqUpdate(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "update", -1)
	if bad != nil {
		return bad
	}
	if len(f.Args) < 3 || len(f.Args)%2 != 1 {
		c.refuse(e.Pos(), "update without a clause outside what is modelled")

		return feUnknown
	}
	base := collChild(c, sc, f.Args[0])
	if base == nil {
		return feInvalid
	}
	ct := collOf(base)
	if ct == nil || (ct.Kind != collSeq && ct.Kind != collDict) {
		c.report(f.Args[0].Pos(), "expected a sequence or mathematical map, but got %s", base)
		return feInvalid
	}
	for i := 1; i < len(f.Args); i += 2 {
		idx := collChild(c, sc, f.Args[i])
		val := collChild(c, sc, f.Args[i+1])
		if idx == nil || val == nil {
			return feInvalid
		}
		if ct.Kind == collSeq && !collInt(idx) {
			c.report(f.Args[i].Pos(), "expected an integer type but got %s", idx)
			return feInvalid
		}
		if ct.Kind == collDict && !feAssignable(idx, ct.Key) {
			c.report(f.Args[i].Pos(), "%s is not assignable to %s", idx, ct.Key)
			return feInvalid
		}
		if !feAssignable(val, ct.Elem) {
			c.report(f.Args[i+1].Pos(), "%s is not assignable to %s", val, ct.Elem)
			return feInvalid
		}
	}
	return base
}

// collSeqSlice types xs[a:b]: optional integer bounds and no capacity
// (seq-slice-fail4).
func collSeqSlice(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.SliceExpr)
	base := collChild(c, sc, x.X)
	if base == nil {
		return feInvalid
	}
	if !collIs(base, collSeq) {
		c.report(x.X.Pos(), "expected a sequence, but got %s", base)
		return feInvalid
	}
	if x.Slice3 {
		c.report(x.Pos(), "sequence slice expressions do not support specifying capacities")
		return feInvalid
	}
	for _, b := range []ast.Expr{x.Low, x.High} {
		if b == nil {
			continue
		}
		bt := collChild(c, sc, b)
		if bt == nil {
			return feInvalid
		}
		if !collInt(bt) {
			c.report(b.Pos(), "expected an integer, but got %s", bt)
			return feInvalid
		}
	}
	return base
}

// collLen types len(c) for the four collection kinds. The operand must be
// pure (ExprTyping.scala:586-597); the result is the untyped integer.
func collLen(c *feCheck, sc *feScope, e ast.Expr) *feType {
	call := feUnparen(e).(*ast.CallExpr)
	arg := collChild(c, sc, call.Args[0])
	if arg == nil {
		return feInvalid
	}
	if collOf(arg) == nil {
		c.report(call.Args[0].Pos(), "expected an array, string, sequence or slice type, but got %s", arg)
		return feInvalid
	}
	// ExprTyping.scala:586-597: purity is asked of a sequence, a set, a
	// multiset and an ADT; a mathematical map is exempt (review T27).
	if collKind(arg) != collDict && !c.pure(call.Args[0], true) {
		c.report(call.Args[0].Pos(), "expected pure expression without permissions, but got %s", call.Args[0])
		return feInvalid
	}
	return collUntypedInt
}

// collConversion types seq(x), set(x), mset(x) and dict(m). The operand
// types Gobra accepts (GhostExprTyping.scala:186-192, 217-246); set takes no
// multiset and mset no set.
func collConversion(kind string) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		f, bad := collForm(c, e, "to "+kind, 1)
		if bad != nil {
			return bad
		}
		arg := collChild(c, sc, f.Args[0])
		if arg == nil {
			return feInvalid
		}
		// GhostExprTyping.scala:207-212, 217-224 match exprType(op) itself,
		// with no underlyingType (unlike ++ two lines above): a NAMED
		// sequence, option or array type is not accepted (review T27b), and
		// neither is the comma-ok type of a lookup such as m[k], for which
		// there is no case (review T66).
		u := feSingle(arg)
		at := u
		if kind == collSeq && arg.Kind == "single" {
			c.report(f.Args[0].Pos(), "expected an array, slice, sequence, or option type, but got %s", arg)
			return feInvalid
		}
		// set, mset and dict look through a named ghost type
		// (GhostExprTyping.scala:226,230,242 use underlyingType; review
		// T44); only seq matches the type itself (:207-224).
		if kind != collSeq {
			named := arg
			if kind == collDict {
				// Only dict looks through the comma-ok type of a map lookup:
				// Single(_: MapT) at :243 (review T55).
				named = u
			}
			if un := feUnder(named); un != nil {
				u, at = un, un
			}
		}
		var accepted bool
		switch kind {
		case collSeq:
			accepted = u != nil && (u.Kind == "array" || u.Kind == "slice" || u.Kind == "ghostslice" || u.Kind == "variadic" ||
				at != nil && (at.Kind == collSeq || at.Kind == collOption))
		case collSet:
			accepted = at != nil && (at.Kind == collSeq || at.Kind == collSet || at.Kind == collOption)
		case collMset:
			accepted = at != nil && (at.Kind == collSeq || at.Kind == collMset || at.Kind == collOption)
		case collDict:
			accepted = u != nil && u.Kind == "gomap"
		}
		if !accepted {
			switch kind {
			case collSeq:
				c.report(f.Args[0].Pos(), "expected an array, slice, sequence, or option type, but got %s", arg)
			case collSet:
				c.report(f.Args[0].Pos(), "expected a sequence, set or option type, but got %s", arg)
			case collMset:
				c.report(f.Args[0].Pos(), "expected a sequence, multiset or option type, but got %s", arg)
			default:
				c.report(f.Args[0].Pos(), "expected a map, but got a %s", arg)
			}
			return feInvalid
		}
		return &feType{Kind: kind, Key: u.Key, Elem: u.Elem}
	}
}

// collNone, collSome and collGet type the option forms. get of none has no
// well-definedness check in Gobra (OPERATIONS.md, Options).
func collNone(c *feCheck, sc *feScope, e ast.Expr) *feType {
	// The parser puts T of none[T] in Type and leaves Args empty
	// (raw_fe_expr.go:264-272); review T28.
	f := feUnparen(e).(*feForm)
	if f.Type == nil {
		c.refuse(e.Pos(), "none without a type outside what is modelled")
		return feUnknown
	}
	elem := collChild(c, sc, f.Type)
	if elem == nil {
		return feInvalid
	}
	return &feType{Kind: collOption, Elem: elem}
}

func collSome(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "some", 1)
	if bad != nil {
		return bad
	}
	elem := collChild(c, sc, f.Args[0])
	if elem == nil {
		return feInvalid
	}
	return &feType{Kind: collOption, Elem: elem}
}

func collGet(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, bad := collForm(c, e, "get", 1)
	if bad != nil {
		return bad
	}
	arg := collChild(c, sc, f.Args[0])
	if arg == nil {
		return feInvalid
	}
	// ghostExprType POptionGet matches exprType(e) itself: a named option
	// type is "expected an option type" (review T27b), and so is the comma-ok
	// type of a lookup (review T66).
	if arg.Kind != collOption {
		c.report(f.Args[0].Pos(), "expected an option type, but got %s", arg)
		return feInvalid
	}
	return arg.Elem
}
