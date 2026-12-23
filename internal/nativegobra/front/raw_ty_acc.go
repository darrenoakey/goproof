package front

import (
	"go/ast"
)

// Typing of acc(e) and acc(e, p) for memory, lane types. The rule is PAccess,
// GhostExprTyping.scala:92-107:
//
//	case n: PAccess =>
//	  val mayInit = isEnclosingMayInit(n)
//	  val permWellDef = error(n.perm, s"expected perm or integer division expression, but got ${n.perm}",
//	    !assignableTo(typ(n.perm), PermissionT, mayInit))
//	  val expWellDef = resolve(n.exp) match {
//	    case Some(_: ap.PredicateCall) => noMessages
//	    case Some(_: ap.PredExprInstance) => noMessages
//	    case _ =>
//	      val argT = exprType(n.exp)
//	      underlyingType(argT) match {
//	        case Single(Type.NilType | _: Type.PointerT | _: Type.SliceT | _: Type.MapT) => noMessages
//	        case _ => error(n, s"expected expression with pointer or predicate type, but got $argT")
//	      }
//	  }
//	  permWellDef ++ expWellDef
//
// The parser has three forms (ParseTreeTranslator.scala:1690-1699): acc(e) is
// PAccess(e, PFullPerm().at(e)); acc(e, _) is PAccess(e, PWildcardPerm());
// acc(e, p) is PAccess(e, p). An acc whose operand is a call is rewritten to a
// PPredicateAccess (:2340), which is the abstraction lane's form:acc:pred and
// form:acc:assertion. Every permission form has type PermissionT
// (GhostExprTyping.scala:391), so the implicit full permission and the wildcard
// always pass the amount check; an integer is assignable to perm
// (Assignability.scala:134), which is the "integer" of the message.
//
// The type is AssertionT (:305). Not compiled.

func init() {
	feAddTyping("types", feTyping{
		Exprs: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// The operand's kind after one reduction of a name: nil, an actual
			// pointer, a slice, a map. A kind no lane has is refused by the
			// fallback, never typed.
			"form:acc":          tyAccess,
			"form:acc:pointer":  tyAccess,
			"form:acc:gpointer": tyAccess,
			"form:acc:slice":    tyAccess,
			"form:acc:gomap":    tyAccess,
			"form:acc:nil":      tyAccess,
		},
	})
}

// tyAccess is acc(e) and acc(e, p) on a location in memory. The parser keeps
// acc(e) with one operand, where upstream has an implicit full permission whose
// type is PermissionT (GhostExprTyping.scala:391): there is no amount to check.
func tyAccess(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*feForm)
	if len(x.Args) == 0 || len(x.Args) > 2 {
		c.refuse(x.Pos(), "acc with %d operands", len(x.Args))
		return feUnknown
	}
	operand := x.Args[0]
	t := tyOperand(c, operand)
	if t == feUnknown {
		return feUnknown
	}
	// The operand's rule, at the whole acc. A kind that no rule here is about, such
	// as a predicate's, is refused rather than reported.
	if u := tySingle(t); u == nil {
		c.report(x.Pos(), "expected expression with pointer or predicate type, but got %s", t)
		return feInvalid
	} else if !tyAccessKind(u.Kind) {
		if tyGoKind(u.Kind) || u.Kind == "ghostslice" {
			c.report(x.Pos(), "expected expression with pointer or predicate type, but got %s", t)
			return feInvalid
		}
		c.refuse(x.Pos(), "acc of a %s", u.Kind)
		return feUnknown
	}
	// The amount's rule, at the amount: assignable to perm. An integer is
	// (Assignability.scala:134), the wildcard was typed fePerm by the
	// dispatcher (raw_fe_walk.go form), and a division under a perm context is.
	if len(x.Args) == 2 {
		p := tyOperand(c, x.Args[1])
		if p == feUnknown {
			return feUnknown
		}
		if !feAssignable(p, fePerm) {
			c.report(x.Args[1].Pos(), "expected perm or integer division expression, but got %s", x.Args[1])
			return feInvalid
		}
	}
	return feAssert
}

// tyAccessKind reports whether a kind is a location in memory that acc is
// defined on (GhostExprTyping.scala:101-103): NilType, PointerT with both of its
// subclasses (Type.scala:81-91), SliceT and MapT. A ghost slice is a GhostSliceT and
// no SliceT (:164), so upstream reports it (review T45).
func tyAccessKind(kind string) bool {
	switch kind {
	case "nil", "pointer", "gpointer", "slice", "gomap":
		return true
	}
	return false
}
