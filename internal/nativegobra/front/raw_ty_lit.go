package front

import (
	"go/ast"
	"go/token"
	"math/big"
)

// Typing of composite literals of Go's types, lane types. The rule is
// literalAssignableTo, property/Assignability.scala:178-277, reported at the
// literal (ExprTyping.scala:232-237). raw_fe_walk.go has already typed the
// literal's type and every element (elements, with the element type as the
// context of an untyped constant), and has resolved the field name of a keyed
// element of a struct. What is left is the structure of the literal: which
// elements are keyed, by what, how many there are, and whether each is
// assignable to its place. Not compiled.

// tyLitElem is one element of a literal with its key, nil where unkeyed.
type tyLitElem struct {
	key, value ast.Expr
	at         token.Pos
}

// tyElems is the keyed view of a literal's elements.
func tyElems(c *feCheck, x *ast.CompositeLit) (out []tyLitElem, ok bool) {
	for _, e := range x.Elts {
		if kv, keyed := e.(*ast.KeyValueExpr); keyed {
			out = append(out, tyLitElem{key: kv.Key, value: kv.Value, at: kv.Pos()})
			continue
		}
		out = append(out, tyLitElem{value: e, at: e.Pos()})
	}
	return out, true
}

// tyKeyIndices is keyElementIndices, Assignability.scala:347-354: a key that is
// a constant integer is its value; any other key is its position. So a key that
// is not constant counts as i, which makes two non-constant keys at different
// positions distinct and a non-constant key collide with the unkeyed element at
// its position only if it is at the same position, which cannot be. Upstream
// reports non-constant keys first (areAllKeysConstant), so this order matters
// only after that check has passed.
func tyKeyIndices(c *feCheck, sc *feScope, es []tyLitElem) []*big.Int {
	out := make([]*big.Int, len(es))
	for i, e := range es {
		out[i] = feNum(i)
		if e.key != nil {
			if v := feConstInt(c, sc, e.key); v != nil {
				out[i] = v
			}
		}
	}
	return out
}

// tyArrayLit is [N]T{..} and [...]T{..}. Assignability.scala:231-237:
//
//	case ArrayT(len, t) =>
//	  areAllKeysConstant(elems) and areAllKeysDisjoint(elems) and
//	  areAllKeysNonNegative(elems) and areAllKeysWithinBounds(elems, len) and
//	  areAllElementsAssignable(elems, t, mayInit)
//
// The messages, in that order, at the literal: "expected integers as keys in
// the literal" (299-305), "found overlapping keys" (314-317), "found negative
// keys" (319-320), "found out-of-bound keys" (322-323), then an unassignable
// value. Every one is placed at the literal: errors(lit, t)(n), with n the
// literal (ExprTyping.scala:236, BaseProperty.scala:85 asError(src)).
//
// Upstream's `and` concatenates reasons (BaseProperty.scala:42-46), so a
// literal that fails several checks gets several messages, all on that one
// node. This handler reports the first and returns feInvalid. The line is the
// same, one annotation covers any number of errors on its line
// (AnnotationBasedTestSuite, COMPARISON.md), and feCheckFile keeps one
// diagnostic per line, so the verdict is the same.
func tyArrayLit(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CompositeLit)
	t := tyOperand(c, e)
	if t == feUnknown {
		return feUnknown
	}
	u := feUnder(feSingle(t))
	es, _ := tyElems(c, x)
	// areAllKeysConstant: a key must evaluate to an integer constant.
	for _, el := range es {
		if el.key != nil && feConstInt(c, sc, el.key) == nil {
			c.report(x.Pos(), "expected integers as keys in the literal")
			return feInvalid
		}
	}
	keys := tyKeyIndices(c, sc, es)
	// areAllKeysDisjoint
	seen := map[string]bool{}
	for _, k := range keys {
		s := k.String()
		if seen[s] {
			c.report(x.Pos(), "found overlapping keys")
			return feInvalid
		}
		seen[s] = true
	}
	// areAllKeysNonNegative, areAllKeysWithinBounds
	for _, k := range keys {
		if k.Sign() < 0 {
			c.report(x.Pos(), "found negative keys")
			return feInvalid
		}
		if k.Cmp(u.Len) >= 0 {
			c.report(x.Pos(), "found out-of-bound keys")
			return feInvalid
		}
	}
	// areAllElementsAssignable
	for _, el := range es {
		if !feAssignable(c.typeOf(el.value), u.Elem) {
			c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.value), u.Elem)
			return feInvalid
		}
	}
	return t
}

// tySliceLit is []T{..}. Assignability.scala:238-242: the checks of an array
// without the upper bound.
func tySliceLit(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CompositeLit)
	t := tyOperand(c, e)
	if t == feUnknown {
		return feUnknown
	}
	u := feUnder(feSingle(t))
	es, _ := tyElems(c, x)
	for _, el := range es {
		if el.key != nil && feConstInt(c, sc, el.key) == nil {
			c.report(x.Pos(), "expected integers as keys in the literal")
			return feInvalid
		}
	}
	keys := tyKeyIndices(c, sc, es)
	seen := map[string]bool{}
	for _, k := range keys {
		s := k.String()
		if seen[s] {
			c.report(x.Pos(), "found overlapping keys")
			return feInvalid
		}
		seen[s] = true
	}
	for _, k := range keys {
		if k.Sign() < 0 {
			c.report(x.Pos(), "found negative keys")
			return feInvalid
		}
	}
	for _, el := range es {
		if !feAssignable(c.typeOf(el.value), u.Elem) {
			c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.value), u.Elem)
			return feInvalid
		}
	}
	return t
}

// tyMapLit is map[K]V{..}. Assignability.scala:250-254:
//
//	areAllElementsKeyed(elems) and areAllKeysAssignable(elems, key, mayInit) and
//	areAllElementsAssignable(elems, t, mayInit) and areAllConstantKeysDifferent(elems, key)
//
// "all elements in the literal must be keyed" (309-310), "key appears twice in
// map literal" (331-345), both at the literal.
func tyMapLit(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CompositeLit)
	t := tyOperand(c, e)
	if t == feUnknown {
		return feUnknown
	}
	u := feUnder(feSingle(t))
	es, _ := tyElems(c, x)
	for _, el := range es {
		if el.key == nil {
			c.report(x.Pos(), "all elements in the literal must be keyed")
			return feInvalid
		}
	}
	for _, el := range es {
		if !feAssignable(c.typeOf(el.key), u.Key) {
			c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.key), u.Key)
			return feInvalid
		}
	}
	for _, el := range es {
		if !feAssignable(c.typeOf(el.value), u.Elem) {
			c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.value), u.Elem)
			return feInvalid
		}
	}
	// areAllConstantKeysDifferent: two constant keys with one value.
	seen := map[string]bool{}
	for _, el := range es {
		s, ok := tyConstKey(c, sc, u.Key, el.key)
		if ok && seen[s] {
			c.report(x.Pos(), "key appears twice in map literal")
			return feInvalid
		}
		if ok { // a key that is no constant equals none (review T18)
			seen[s] = true
		}
	}
	return t
}

// tyConstKey is the value of a constant key of a comparable type, as a string;
// ok is false for a key that is not constant or of a type upstream does not
// evaluate. Assignability.scala:331-345. A key that is a bare name is a
// PIdentifierKey and not a PExpCompositeVal, and constVal (:332-335) leaves it out,
// even if it names a constant (review T18). true and false are names for this parser and
// literals upstream, so they count (review T53).
func tyConstKey(c *feCheck, sc *feScope, t *feType, key ast.Expr) (string, bool) {
	if id, name := key.(*ast.Ident); name {
		if _, literal := c.constBool(id); !literal || c.uses[id] != nil {
			return "", false
		}
	}
	switch u := feUnder(feSingle(t)); {
	case feIsInt(u):
		if v := feConstInt(c, sc, key); v != nil {
			return v.String(), true
		}
	case u.Kind == "bool":
		if v, ok := c.constBool(key); ok {
			return map[bool]string{true: "true", false: "false"}[v], true
		}
	case u.Kind == "string":
		if v, ok := c.constString(key); ok {
			return v, true
		}
	}
	return "", false
}

// tyStructLit is T{..} for a struct. Assignability.scala:181-204:
//
//	if (elems.isEmpty) successProp
//	else if (elems.exists(_.key.nonEmpty)) {       // all must be keyed
//	  failedProp("for struct literals either all or none elements must be keyed", !elems.forall(_.key.nonEmpty)) and
//	  propForall(elems, e => e.key.map {
//	    case PIdentifierKey(id) if tmap.contains(id.name) => compositeValAssignableTo(e.exp, tmap(id.name), mayInit)
//	    case v => failedProp(s"got $v but expected field name")
//	  }.getOrElse(successProp))
//	} else if (elems.size == s.embedded.size + s.fields.size) { ..assignable in order.. }
//	else failedProp("number of arguments does not match structure")
//
// The core's elements has already refused a keyed element whose key is not a
// name and reported one that names no field (raw_fe_walk.go elements).
func tyStructLit(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CompositeLit)
	t := tyOperand(c, e)
	if t == feUnknown {
		return feUnknown
	}
	u := feUnder(feSingle(t))
	es, _ := tyElems(c, x)
	if len(es) == 0 {
		return t
	}
	keyed := 0
	for _, el := range es {
		if el.key != nil {
			keyed++
		}
	}
	// either all or none
	if keyed != 0 && keyed != len(es) {
		c.report(x.Pos(), "for struct literals either all or none elements must be keyed")
		return feInvalid
	}
	if keyed != 0 {
		for _, el := range es {
			id := el.key.(*ast.Ident)
			f, ok := tyField(u, id.Name)
			if !ok {
				// Reported by the core already ("got unknown identifier").
				return feInvalid
			}
			if !feAssignable(c.typeOf(el.value), f.Type) {
				c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.value), f.Type)
				return feInvalid
			}
		}
		return t
	}
	if len(es) != len(u.Fields) {
		c.report(x.Pos(), "number of arguments does not match structure")
		return feInvalid
	}
	for i, el := range es {
		f := u.Fields[i]
		if !feAssignable(c.typeOf(el.value), f.Type) {
			c.report(x.Pos(), "%s is not assignable to %s", c.typeOf(el.value), f.Type)
			return feInvalid
		}
	}
	return t
}

// tyField finds a field of a struct by name. An embedded field is a field whose
// name is the type's name, as in Go.
func tyField(u *feType, name string) (feFieldType, bool) {
	for _, f := range u.Fields {
		if f.Name == name {
			return f, true
		}
	}
	return feFieldType{}, false
}
