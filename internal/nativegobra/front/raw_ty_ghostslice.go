package front

import "go/ast"

// Typing of ghost []T, lane types: PGhostSliceType, GhostTypeTyping.scala:29, :53. It is a
// type of its own, assignable only to the same one (TypeIdentity.scala:33), and every rule
// for x[i], x[i:j], len, cap, make and nil that takes a slice takes it too: those are in
// raw_ty_expr.go under the kind ghostslice. A range over one is an error
// (StmtTyping.scala:131-138), as is acc of one (review T45). Where the type may stand, and
// that ghost code may write only to such slices, is the ghost separation's. Not compiled.

func init() {
	feAddTyping("types ghost slices", feTyping{
		Types: map[string]func(*feCheck, *feScope, ast.Expr) *feType{"type:ghost slice": tyGhostSliceType},
		// Assignability.scala:244-248 has the rule of a slice again.
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{"lit:ghostslice": tySliceLit},
	})
}

func tyGhostSliceType(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*feForm) // its operand is T, not []T
	if len(x.Args) != 1 {
		c.refuse(x.Pos(), "a ghost slice with %d types", len(x.Args))
		return feUnknown
	}
	elem := tyChild(c, x.Args[0])
	if elem == feUnknown {
		return feUnknown
	}
	return &feType{Kind: "ghostslice", Elem: elem}
}
