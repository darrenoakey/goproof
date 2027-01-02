// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostWellDef.scala:20-32,188-206; BaseTyping.scala:49-105.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

// Supply only actual scoped local rules. In particular, none of these edges
// can be replaced by ordinary well-definedness or a permissive default.
type scopedGhostSeparationLocal struct {
	member sourcebase.ScopedEval[ast.PMember, []sourcebase.Message]
	stmt   sourcebase.ScopedEval[ast.PStatement, []sourcebase.Message]
	expr   sourcebase.ScopedEval[ast.PExpression, []sourcebase.Message]
	typ    sourcebase.ScopedEval[ast.PType, []sourcebase.Message]
	misc   sourcebase.ScopedEval[ast.PMisc, []sourcebase.Message]
}

func newScopedGhostSeparated(
	ctx st.ExternalTypeInfo,
	children *scopedChildValidity,
	entity sourcebase.ScopedEval[ast.PIdnNode, st.Entity],
	local scopedGhostSeparationLocal,
) ScopedWellDefinedness[ast.PNode] {
	if local.member == nil || local.stmt == nil || local.expr == nil || local.typ == nil || local.misc == nil {
		panic("scoped ghost separation requires every local rule")
	}
	var separated ScopedWellDefinedness[ast.PNode]
	signature := func(s *sourcebase.AttributeScope, args []ast.PParameter, result *ast.PResult) ValidityMessages {
		for _, arg := range args {
			if !separated.ValidIn(s, arg) {
				return UnsafeMessage(true)
			}
		}
		return UnsafeMessage(!separated.ValidIn(s, result))
	}
	idSeparated := ScopedWellDefWithValidity[ast.PIdnNode]("idGhostSeparation",
		func(s *sourcebase.AttributeScope, id ast.PIdnNode) bool { return children.visitChildren(s, id) },
		func(s *sourcebase.AttributeScope, id ast.PIdnNode) ValidityMessages {
			e := entity(s, id)
			if regular, ok := e.(st.Regular); ok && regular.Context() != ctx {
				// Pinned rule assumes an imported entity is well-formed.
				return UnsafeMessage(false)
			}
			switch x := e.(type) {
			case *st.SingleLocalVariable:
				exp := x.Exp()
				return UnsafeMessage(exp.IsDefined() && !separated.ValidIn(s, exp.Get()))
			case *st.Function:
				return signature(s, x.Decl.Args.Values(), x.Decl.Result)
			case *st.Closure:
				return signature(s, x.Lit.Decl.Args.Values(), x.Lit.Decl.Result)
			default:
				return UnsafeMessage(false)
			}
		})
	separated = ScopedIndependentWellDef[ast.PNode]("wellGhostSeparated",
		func(s *sourcebase.AttributeScope, n ast.PNode) bool {
			if !children.isWellDefinedIn(s, n) {
				return false
			}
			// Unlike ordinary child validity, ghost separation traverses
			// every raw child, with the dedicated identifier safety gate.
			for _, child := range children.child.Apply(n) {
				if id, ok := child.(ast.PIdnNode); ok {
					if !idSeparated.ValidIn(s, id) {
						return false
					}
				} else if !separated.ValidIn(s, child) {
					return false
				}
			}
			return true
		},
		func(s *sourcebase.AttributeScope, n ast.PNode) ([]sourcebase.Message, bool) {
			switch x := n.(type) {
			case ast.PMember:
				return local.member(s, x), true
			case ast.PStatement:
				return local.stmt(s, x), true
			case ast.PExpression:
				return local.expr(s, x), true
			case ast.PType:
				return local.typ(s, x), true
			case ast.PMisc:
				return local.misc(s, x), true
			default:
				// Exact pinned partial function domain. The guard above
				// still evaluates all ghost children for these nodes.
				return nil, false
			}
		})
	return separated
}
