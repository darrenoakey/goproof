package front

import (
	"go/ast"
	"go/token"
	"math/big"
)

// Typing of Go's expressions over Go's types, lane types. The rule of each
// handler is upstream's, at the line named; docs/parity-lanes/types/RULES.md.
// raw_fe_walk.go reaches these keys through c.rule, which tries stem:kind and
// then stem. A lane registers a key once: the generic key is this lane's and
// decides by the kind of its first operand, so no stem:kind key of the same
// stem is registered here. The collections lane's stem:kind keys (call:len:seq,
// index:seq, slice:seq, ...) are looked up first and take a collection operand;
// this lane's generic handler never sees one. If it does, it refuses. The one
// exception is un:*:gpointer, a different handler that refuses a ghost pointer,
// which is the heap lane's. Not compiled.

func init() {
	feAddTyping("types", feTyping{
		Exprs: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// x[i]. ExprTyping.scala:369-430, type 790-810.
			"index":         tyIndex,
			"index:pointer": tyIndex, // a pointer to an array
			"index:gomap":   tyMapIndex,
			// x[l:h:c]. ExprTyping.scala:432-474, type 812-833, bounds 706-732.
			"slice": tySlice,
			// len, cap, new, make. ExprTyping.scala:586-641, types 850, 863, 1192-1199.
			"call:len":  tyLen,
			"call:cap":  tyCap,
			"call:new":  tyNew,
			"call:make": tyMake,
			// A composite literal of an array, a slice, a map or a struct.
			// Assignability.scala:178-277, reported at the literal (ExprTyping.scala:232-237).
			"lit:array":  tyArrayLit,
			"lit:slice":  tySliceLit,
			"lit:gomap":  tyMapLit,
			"lit:struct": tyStructLit,
			// *p and &x. ExprTyping.scala:47-55, 105-112; 476, 834-836.
			"un:*":          tyDeref,
			"un:*:gpointer": tyDeref, // refused below: a ghost pointer is the heap lane's
			"un:&":          tyAddress,
			// A conversion T(x) comes as call:conversion and call:conversion:KIND.
			// ExprTyping.scala:263-271, type 774; Convertibility.scala.
			"call:conversion": tyConversion,
			// == != < <= > >= of operands that are not collections.
			// ExprTyping.scala:485-506, type 844-846.
			"bin:==": tyComparison(token.EQL), "bin:!=": tyComparison(token.NEQ),
			"bin:<": tyComparison(token.LSS), "bin:<=": tyComparison(token.LEQ),
			"bin:>": tyComparison(token.GTR), "bin:>=": tyComparison(token.GEQ),
		},
	})
}

// tySingle is the one type of t, or nil if t is not a single type: a call with
// no result or with several. Upstream's rules match Single(..) and otherwise
// fall to their last case with a message (ExprTyping.scala:428, 457, 596, 607,
// 52), so a caller that gets nil reports with its own fallback; feUnder(nil)
// is nil and u.Kind would crash (review T4).
func tySingle(t *feType) *feType { return feUnder(feSingle(t)) }

// tyOperand reads the type of an operand. The dispatcher has typed every child
// and skipped the handler when one is feInvalid or feUnknown, so a bad type
// here means a child it did not record: refused, never passed over.
func tyOperand(c *feCheck, e ast.Expr) *feType {
	t := c.typeOf(e)
	if feBad(t) {
		c.refuse(e.Pos(), "its type was not inferred")
		return feUnknown
	}
	return t
}

// tyArrayLen is the length of an array, or of what an actual pointer points
// to when that is an array, or nil. The base is reduced once (upstream's
// underlyingType(baseType), ExprTyping.scala:375), so a named array type has
// its length; the pointer cases then name ActualPointerT(_: ArrayT) (:380,
// 447, 590, 602), whose ArrayT is matched as it is: a pointer to a named type that
// is an array has no length and no elements (:591-592, review T12). An array itself has its length: it was
// dropped in the T12 fix, and a[0] then compared with nil (review T37).
func tyArrayLen(t *feType) *big.Int {
	u := tySingle(t)
	if u == nil {
		return nil
	}
	switch u.Kind {
	case "array":
		return u.Len
	case "pointer":
		if u.Elem.Kind == "array" {
			return u.Elem.Len
		}
	}
	return nil
}

// tyWrapped reports whether t is the element of a map, or another value that could be
// two, of a type without a name. underlyingType takes only a named type out of its
// Single (UnderlyingType.scala:28), so the rules of len, cap and x[i:j], which do not
// match Single themselves, find no array or slice in it (review T12, T24). x[i] does.
func tyWrapped(t *feType) bool {
	u := feUnder(t)
	return u != nil && u.Kind == "single"
}

// tyIndex is x[i] on an array, a pointer to an array, a slice or a string.
// ExprTyping.scala:369-386:
//
//	case (ArrayT(l, _), IntT(_)) => error(index, s"index $index is out of bounds",
//	    !idxOpt.forall(i => i >= 0 && i < l))
//	case (PointerT(ArrayT(l, _)), IntT(_)) => (the same)
//	case (_: SliceT | _: GhostSliceT, IntT(_)) => noMessages
//	case (VariadicT(_), IntT(_))            => noMessages
//	case (StringT, IntT(_)) => (constant check against the constant string)
//	...
//	case (bt, it) => error(index, s"$it index is not a proper index of $bt")
//
// and for a base of another kind altogether, 426-428. The type is the element,
// and uint8 for a string (790-804).
func tyIndex(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.IndexExpr)
	base, idx := tyOperand(c, x.X), tyOperand(c, x.Index)
	if base == feUnknown || idx == feUnknown {
		return feUnknown
	}
	u, i := tySingle(base), tySingle(idx)
	if u == nil || i == nil || !feIsInt(i) {
		// ExprTyping.scala:427-428: no pattern takes these types; the message
		// is at the index. A call with several results lands here.
		c.report(x.Index.Pos(), "%s index is not a proper index of %s", idx, base)
		return feInvalid
	}
	switch {
	case u.Kind == "array", tyArrayLen(base) != nil:
		l := tyArrayLen(base)
		if v := feConstInt(c, sc, x.Index); v != nil && (v.Sign() < 0 || v.Cmp(l) >= 0) {
			c.report(x.Index.Pos(), "index %s is out of bounds", x.Index)
			return feInvalid
		}
		if u.Kind == "array" {
			return u.Elem
		}
		return feUnder(feUnder(u.Elem)).Elem
	case u.Kind == "slice", u.Kind == "ghostslice", u.Kind == "variadic":
		return u.Elem
	case u.Kind == "string":
		// ExprTyping.scala:406-411: for a constant base and a constant index
		// with cIdx < 0 || cBase.length <= cIdx, Message(n, s"$cIdx is not a
		// valid index of string $cBase."). The base is printed as Gobra prints
		// a literal, in quotes.
		if base, ok := c.constString(x.X); ok {
			if v := feConstInt(c, sc, x.Index); v != nil && (v.Sign() < 0 || v.Int64() >= int64(len(base))) {
				c.report(x.Pos(), "%s is not a valid index of string \"%s\".", x.Index, base)
				return feInvalid
			}
		}
		return &feType{Kind: "uint8"}
	}
	c.report(x.Index.Pos(), "%s index is not a proper index of %s", idx, base)
	return feInvalid
}

// tyMapIndex is m[k] on a map. ExprTyping.scala:388-405: the index is
// assignable to the key type, else "%s is not assignable to map key of %s" at
// the index. The type is the element as one value, or (V, bool) as two (805-807).
func tyMapIndex(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.IndexExpr)
	base, idx := tyOperand(c, x.X), tyOperand(c, x.Index)
	if base == feUnknown || idx == feUnknown {
		return feUnknown
	}
	m, i := tySingle(base), tySingle(idx)
	if m == nil || i == nil {
		// ExprTyping.scala:427-428: no pattern takes a base or an index that is
		// not a single type; the message is at the index.
		c.report(x.Index.Pos(), "%s index is not a proper index of %s", idx, base)
		return feInvalid
	}
	if !feAssignable(idx, m.Key) && !feAssignable(i, m.Key) {
		c.report(x.Index.Pos(), "%s is not assignable to map key of %s", idx, m.Key)
		return feInvalid
	}
	return &feType{Kind: "single", Elem: m.Elem, Args: []*feType{m.Elem, feBool}}
}

// tySlice is x[l:h:c]. ExprTyping.scala:432-474:
//
//	case (ArrayT(l, _), None | Some(IntT(_)), ...) =>
//	  arraySliceBounds(n, low, high, cap, length = Some(l)) ++
//	    error(base, s"array $base is not addressable", !addressable(base))
//	case (ActualPointerT(ArrayT(l, _)), ...) => arraySliceBounds(.. length = Some(l))
//	case (_: SliceT | _: GhostSliceT, ...)    => arraySliceBounds(.. length = None)
//	case (StringT, None | Some(IntT(_)), None | Some(IntT(_)), None) =>
//	  arraySliceBounds(n, low, high, cap, length = stringConstantEval(base) map (_.length))
//	case (bt, lt, ht, ct) => error(n, s"invalid slice with base $bt and indexes $lt, $ht, and $ct")
//
// with arraySliceBounds at 706-732. The type is []Elem for an array, else the
// base type (812-822).
func tySlice(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.SliceExpr)
	base := tyOperand(c, x.X)
	if base == feUnknown {
		return feUnknown
	}
	u := tySingle(base)
	low, high, max := x.Low, x.High, x.Max
	if u == nil || tyWrapped(base) {
		// ExprTyping.scala:456-457, the last case: a base that is not a single
		// type. Reported at the expression.
		c.report(x.Pos(), "invalid slice with base %s and indexes %s, %s, and %s", base, low, high, max)
		return feInvalid
	}
	for _, b := range []ast.Expr{low, high, max} {
		if b == nil {
			continue
		}
		if t := tyOperand(c, b); t == feUnknown {
			return feUnknown
		} else if !feIsInt(t) {
			// The patterns (:437-454) take IntT for a bound as it is: neither a
			// named type nor the element of a map is one (review T12). The
			// fallback reports.
			c.report(x.Pos(), "invalid slice with base %s and indexes %s, %s, and %s", base, low, high, max)
			return feInvalid
		}
	}
	length := tyArrayLen(base)
	var isString bool
	switch {
	case u.Kind == "array":
		// ExprTyping.scala:439: addressable(base), the Shared rule alone; a
		// composite literal is not added here, as effAddressable adds it for &
		// (review T13). So [3]int{1, 2, 3}[:] is an error, as upstream has it.
		if !c.shared(x.X) {
			c.report(x.X.Pos(), "array %s is not addressable", x.X)
			return feInvalid
		}
	case tyArrayLen(base) != nil: // ActualPointerT(ArrayT), ExprTyping.scala:447
	case u.Kind == "slice", u.Kind == "ghostslice":
		length = nil
	case u.Kind == "string":
		isString = true
		if max != nil {
			c.report(x.Pos(), "invalid slice with base %s and indexes %s, %s, and %s", base, low, high, max)
			return feInvalid
		}
		// ExprTyping.scala:454: arraySliceBounds(.., length = stringConstantEval(base) map (_.length)).
		length = nil
		if base, ok := c.constString(x.X); ok {
			length = big.NewInt(int64(len(base)))
		}
	default:
		c.report(x.Pos(), "invalid slice with base %s and indexes %s, %s, and %s", base, low, high, max)
		return feInvalid
	}
	// arraySliceBounds, ExprTyping.scala:706-732.
	var lc, hc, cc *big.Int
	if low != nil {
		lc = feConstInt(c, sc, low)
	} else {
		lc = big.NewInt(0)
	}
	if high != nil {
		hc = feConstInt(c, sc, high)
	} else {
		hc = length
	}
	if max != nil {
		cc = feConstInt(c, sc, max)
	}
	within := func(v *big.Int) bool { return v.Sign() >= 0 && (length == nil || v.Cmp(length) <= 0) }
	if lc != nil && !within(lc) {
		c.report(low.Pos(), "index %s is out of bounds", low)
		return feInvalid
	}
	if hc != nil && !within(hc) {
		c.report(high.Pos(), "index %s is out of bounds", high)
		return feInvalid
	}
	if cc != nil && !within(cc) {
		c.report(max.Pos(), "index %s is out of bounds", max)
		return feInvalid
	}
	if lc != nil && hc != nil && within(lc) && within(hc) && lc.Cmp(hc) > 0 {
		c.report(x.Pos(), "invalid slice indices: low > high")
		return feInvalid
	}
	if hc != nil && cc != nil && within(hc) && within(cc) && hc.Cmp(cc) > 0 {
		c.report(x.Pos(), "invalid slice indices: high > cap")
		return feInvalid
	}
	switch {
	case u.Kind == "array", tyArrayLen(base) != nil:
		return &feType{Kind: "slice", Elem: tyArrayElem(u)}
	case isString:
		return base
	}
	return base
}

func tyArrayElem(u *feType) *feType {
	if feIsPointer(u) {
		return feUnder(feUnder(u.Elem)).Elem
	}
	return u.Elem
}

// tyAddressable is effAddressable, Addressability.scala:20-23: a composite
// literal, else addressable(e), which is addressability(e) == Shared. Shared is
// Gobra's rule, not Go's: a variable only when it was declared with @ or is in a
// share clause (addressable is a flag per declared name, Ast.scala:167, 259),
// a dereference, a slice element, an element of a shared array, a field of a
// shared value. The frontend's c.shared is that rule (raw_fe_walk.go).
func tyAddressable(c *feCheck, sc *feScope, e ast.Expr) bool {
	if _, lit := feUnparen(e).(*ast.CompositeLit); lit {
		return true
	}
	return c.shared(e)
}

// tyLen is len(x). ExprTyping.scala:586-596 and typeOfPLength, 1192-1199:
//
//	case _: ArrayT | _: SliceT | _: GhostSliceT | StringT | _: VariadicT | _: MapT => INT_TYPE
//	case ActualPointerT(_: ArrayT) => INT_TYPE
//	case _: SequenceT | _: SetT | _: MultisetT | _: MathMapT | _: AdtT => UNTYPED_INT_CONST
//	case t => violation(s"unexpected argument ${expr.exp} of type $t passed to len")
//
// with, for the well-definedness, "expected an array, string, sequence or slice
// type, but got $typ" at the argument (596) for any other type.
func tyLen(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) != 1 {
		c.refuse(x.Pos(), "len with %d operands", len(x.Args))
		return feUnknown
	}
	t := tyOperand(c, x.Args[0])
	if t == feUnknown {
		return feUnknown
	}
	u := tySingle(t)
	if u == nil || tyWrapped(t) {
		// ExprTyping.scala:595: a call with no result or several is no array,
		// string, sequence or slice type; at the argument.
		c.report(x.Args[0].Pos(), "expected an array, string, sequence or slice type, but got %s", t)
		return feInvalid
	}
	switch {
	case u.Kind == "array", u.Kind == "slice", u.Kind == "ghostslice", u.Kind == "string", u.Kind == "variadic", u.Kind == "gomap",
		u.Kind == "pointer" && tyArrayLen(t) != nil: // ActualPointerT(ArrayT)
		return feInt
	}
	if !tyGoKind(u.Kind) {
		// A kind this lane does not model: upstream may give it a length (an ADT
		// has one, E:594; a collection's key is the collections lane's). A
		// report here could be a type error on legal code. Refuse.
		c.refuse(x.Args[0].Pos(), "len of a %s", u.Kind)
		return feUnknown
	}
	c.report(x.Args[0].Pos(), "expected an array, string, sequence or slice type, but got %s", u)
	return feInvalid
}

// tyCap is cap(x). ExprTyping.scala:598-608: an array, a slice, a ghost slice
// or a pointer to an array; else "expected an array or slice type, but got
// $typ" at the argument. The type is INT_TYPE (850).
func tyCap(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) != 1 {
		c.refuse(x.Pos(), "cap with %d operands", len(x.Args))
		return feUnknown
	}
	t := tyOperand(c, x.Args[0])
	if t == feUnknown {
		return feUnknown
	}
	u := tySingle(t)
	if u == nil || tyWrapped(t) {
		// ExprTyping.scala:606: at the argument.
		c.report(x.Args[0].Pos(), "expected an array or slice type, but got %s", t)
		return feInvalid
	}
	switch {
	case u.Kind == "array", u.Kind == "slice", u.Kind == "ghostslice",
		u.Kind == "pointer" && tyArrayLen(t) != nil: // ActualPointerT(ArrayT)
		return feInt
	}
	if !tyGoKind(u.Kind) {
		c.refuse(x.Args[0].Pos(), "cap of a %s", u.Kind)
		return feUnknown
	}
	c.report(x.Args[0].Pos(), "expected an array or slice type, but got %s", u)
	return feInvalid
}

// tyNew is new(T). ExprTyping.scala:609 (no check beyond the children) and
// 863: ActualPointerT(typeSymbType(typ)) outside ghost code.
func tyNew(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) != 1 || x.Ellipsis.IsValid() {
		c.refuse(x.Pos(), "new with %d operands", len(x.Args))
		return feUnknown
	}
	t := tyOperand(c, x.Args[0])
	if t == feUnknown {
		return feUnknown
	}
	// ExprTyping.scala:863: new in ghost code gives a ghost pointer,
	// gpointer[T], not an actual one. The frontend records whether a node is in
	// ghost code (c.within), and no lane registers type:gpointer yet, so the
	// ghost form is refused: pointer-creation-fail01.gobra:14 is an error
	// upstream that a plain pointer would accept (review T6).
	if c.within[x] {
		c.refuse(x.Pos(), "new in ghost code, which gives a ghost pointer")
		return feUnknown
	}
	return &feType{Kind: "pointer", Elem: t}
}

// tyMake is make(T, n...). ExprTyping.scala:611-641.
func tyMake(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) == 0 {
		// The type is not typed yet; the dispatcher typed only the arguments.
		c.refuse(x.Pos(), "make without a type")
		return feUnknown
	}
	typ := tyOperand(c, x.Args[0])
	if typ == feUnknown {
		return feUnknown
	}
	for _, a := range x.Args[1:] {
		t := tyOperand(c, a)
		if t == feUnknown {
			return feUnknown
		}
		if !feAssignable(t, feInt) {
			c.report(a.Pos(), "%s is not assignable to %s", t, feInt)
			return feInvalid
		}
		if v := feConstInt(c, sc, a); v != nil && v.Sign() < 0 {
			c.report(a.Pos(), "arguments to make must be non-negative")
			return feInvalid
		}
	}
	u := feUnder(feSingle(typ))
	n := len(x.Args) - 1
	switch u.Kind {
	case "slice", "ghostslice":
		switch {
		case n > 2:
			c.report(x.Pos(), "too many arguments to make(%s)", x.Args[0])
			return feInvalid
		case n == 0:
			c.report(x.Pos(), "missing len argument to make(%s)", x.Args[0])
			return feInvalid
		}
		if n == 2 {
			l, cp := feConstInt(c, sc, x.Args[1]), feConstInt(c, sc, x.Args[2])
			if l != nil && cp != nil && l.Cmp(cp) > 0 {
				c.report(x.Pos(), "len larger than cap in make(%s)", x.Args[0])
				return feInvalid
			}
		}
	case "gomap":
		if n > 1 {
			c.report(x.Pos(), "too many arguments passed to make(%s)", x.Args[0])
			return feInvalid
		}
		if !feComparableType(u.Key) {
			c.report(x.Args[0].Pos(), "key type %s is not comparable", x.Args[0])
			return feInvalid
		}
	default:
		c.report(x.Args[0].Pos(), "cannot make type %s", x.Args[0])
		return feInvalid
	}
	return typ
}

// tyDeref is *p. ExprTyping.scala:47-55: exprType(base) must be Single(PointerT(_)),
// else "expected pointer type but got $t" at p. The type is the element (105-112).
func tyDeref(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.StarExpr)
	t := tyOperand(c, x.X)
	if t == feUnknown {
		return feUnknown
	}
	// ExprTyping.scala:50-52 matches the type of the operand as it is, not
	// reduced: Single(PointerT(_)), else "expected pointer type but got $t".
	// A named type that stands for a pointer does not match (review T12).
	if one := feSingle(t); one == nil {
		c.report(x.Pos(), "expected pointer type but got %s", t)
		return feInvalid
	} else if one.Kind == "gpointer" {
		c.refuse(x.Pos(), "a ghost pointer")
		return feUnknown
	} else if !feIsPointer(one) {
		c.report(x.Pos(), "expected pointer type but got %s", t)
		return feInvalid
	} else {
		return one.Elem
	}
}

// tyAddress is &x. ExprTyping.scala:476: isExpr(e) ++ effAddressable.errors(e)(e).
// The type is the pointer to x's type (834-836).
func tyAddress(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.UnaryExpr)
	t := tyOperand(c, x.X)
	if t == feUnknown {
		return feUnknown
	}
	if !tyAddressable(c, sc, x.X) {
		// createBinaryProperty("effective addressable"): "property error: got X
		// that is not effective addressable", placed by errors(e)(e) at x.X.
		c.report(x.X.Pos(), "got %s that is not effective addressable", x.X)
		return feInvalid
	}
	// ExprTyping.scala:834-836: & of a GHOST LOCATION gives gpointer[T], of an
	// actual one *T, and "we do not care whether the reference itself is in a
	// ghost context or not but whether exp is ghost". So a contract, which is
	// ghost code, takes acc(&x.f) with an actual f. Whether the location is
	// ghost is upstream's isGhostLocation, which the frontend's ghost
	// separation answers (feSeparation.location: a ghost name, a ghost field,
	// behind a ghost pointer or a ghost slice). Its queries read only what
	// typing has recorded, so it can be asked here, before the pass runs.
	// gpointer is no lane's type, so a ghost location is refused (review T6,
	// corrected by T38): undecided, never an actual pointer to a ghost one.
	if (&feSeparation{c, map[ast.Node]bool{}, map[*ast.IfStmt]bool{}}).location(x.X) {
		c.refuse(x.Pos(), "& of a ghost location, which gives a ghost pointer")
		return feUnknown
	}
	return &feType{Kind: "pointer", Elem: t}
}

// tyConversion is T(x). ExprTyping.scala:263-271:
//
//	error(n, ".. Cannot reveal a conversion.", n.reveal) ++
//	  convertibleTo.errors(exprType(p.arg), typ, mayInit)(n) ++ isExpr(p.arg).out ++ argWithinBounds
//
// so the message is at the call, from Convertibility.scala:18-20:
// "$left is not convertible to $right". argWithinBounds is intExprWithinTypeBounds
// for an integer target (734-746). The type is T (774).
func tyConversion(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.CallExpr)
	to := tyOperand(c, x.Fun)
	if to == feUnknown {
		return feUnknown
	}
	from := tyOperand(c, x.Args[0])
	if from == feUnknown {
		return feUnknown
	}
	if !feConvertible(from, to) {
		c.report(x.Pos(), "%s is not convertible to %s", from, to)
		return feInvalid
	}
	// intExprWithinTypeBounds: a constant operand must be within T's bounds.
	if u := feUnder(feSingle(to)); feIsInt(u) {
		if v := feConstInt(c, sc, x.Args[0]); v != nil && !tyWithin(v, to) {
			c.report(x.Args[0].Pos(), "constant expression %s overflows %s", x.Args[0], to)
			return feInvalid
		}
	}
	return to
}

// tyComparison is == != < <= > >=. ExprTyping.scala:485-506:
//
//	val fstAssignable = assignableTo.errors(l, r, mayInit)(n)
//	val sndAssignable = assignableTo.errors(r, l, mayInit)(n)
//	val assignable = if (either is empty) noMessages else error(n, "neither operand is assignable to the type of the other operand")
//	val applicable = ... PEquals | PUnequals => comparableTypes.errors(l, r)(n)
//	                   PLess | PAtMost | PGreater | PAtLeast => orderedType.errors(l)(n.left) ++ orderedType.errors(r)(n.right)
//
// The comparable message is Comparability.scala:15-17 "$left is not comparable
// with $right". The type is boolean (844-846).
func tyComparison(op token.Token) func(c *feCheck, sc *feScope, e ast.Expr) *feType {
	return func(c *feCheck, sc *feScope, e ast.Expr) *feType {
		x := feUnparen(e).(*ast.BinaryExpr)
		l, r := tyOperand(c, x.X), tyOperand(c, x.Y)
		if l == feUnknown || r == feUnknown {
			return feUnknown
		}
		if !feAssignable(l, r) && !feAssignable(r, l) {
			c.report(x.Pos(), "neither operand is assignable to the type of the other operand")
			return feInvalid
		}
		switch op {
		case token.EQL, token.NEQ:
			if !feComparable(l, r) {
				c.report(x.Pos(), "%s is not comparable with %s", l, r)
				return feInvalid
			}
		default:
			good := true
			for _, y := range []ast.Expr{x.X, x.Y} {
				if t := c.typeOf(y); !tyOrdered(t) {
					c.report(y.Pos(), "%s is not an ordered type", t)
					good = false
				}
			}
			if !good {
				return feInvalid
			}
		}
		return feBool
	}
}

// tyOrdered is orderedType, Orderability.scala:14-23.
func tyOrdered(t *feType) bool {
	u := feUnder(feSingle(t))
	if u == nil {
		return false
	}
	return feIsInt(u) || u.Kind == "perm" || feIsFloat(u) || u.Kind == "string"
}

// tyGoKind reports whether a kind is one this lane has read a rule for: the
// kinds of Go's own types and the basic ones, from the list of feType
// (raw_fe_types.go). A kind not in it belongs to another lane or to no one,
// and no message of this lane speaks about it.
func tyGoKind(kind string) bool {
	switch kind {
	case "bool", "string", "perm", "assertion", "nil", "type", "int", "int8", "int16", "int32", "int64", "rune",
		"uint", "uint8", "byte", "uint16", "uint32", "uint64", "uintptr", "untypedint",
		"float32", "float64", "untypedfloat", "array", "slice", "ghostslice", "variadic", "pointer", "chan",
		"gomap", "struct", "named", "func", "tuple", "pred", "single":
		return true
	}
	return false
}
