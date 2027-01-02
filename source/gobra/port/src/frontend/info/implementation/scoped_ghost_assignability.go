// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostAssignability.scala:81–159, source assignment modes and diagnostics.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info/implementation/property"
	gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
)

type scopedGhostAssignments struct {
	ghost        *scopedGhostLocationOwner
	parameter    sourcebase.ScopedEval[ast.PParameter, bool]
	wellSeparated sourcebase.ScopedEval[ast.PNode, bool]
}

func scopedGhostAssignTo[L any](s *sourcebase.AttributeScope,
	typing sourcebase.ScopedEval[ast.PExpression, gs.GhostType],
	message func(*sourcebase.AttributeScope, bool, L) []sourcebase.Message,
	rights []ast.PExpression, lefts []L,
) []sourcebase.Message {
	out := sourcebase.NoMessages()
	switch property.NonStrictAssignMode(len(lefts), len(rights)) {
	case property.Single:
		for i, r := range rights {
			out = scopedAppendMessages(out, message(s, typing(s, r).IsGhost(), lefts[i]))
		}
		return out
	case property.Multi:
		g := typing(s, rights[0])
		for i, l := range lefts {
			out = scopedAppendMessages(out, message(s, g.IsIdxGhost(i), l))
		}
		return out
	case property.Variadic:
		if len(lefts)-1 == len(rights) || len(rights) >= len(lefts) {
			for i, r := range rights {
				out = scopedAppendMessages(out, message(s, typing(s, r).IsGhost(), lefts[min(i, len(lefts)-1)]))
			}
			return out
		}
	}
	panic("assignment mismatch")
}

func (a scopedGhostAssignments) assigneeIn(s *sourcebase.AttributeScope, exprs []ast.PExpression, lefts []ast.PAssignee) []sourcebase.Message {
	return scopedGhostAssignTo(s, a.ghost.ResultTypingIn, a.assigneeMessageIn, exprs, lefts)
}

func (a scopedGhostAssignments) assigneeMessageIn(s *sourcebase.AttributeScope, rightGhost bool, left ast.PAssignee) []sourcebase.Message {
	o := a.ghost.o
	if o.def.EnclosingGhostIn(s, left) {
		return sourcebase.ErrorMessage(left, "ghost error: only ghost locations can be assigned to in ghost code", !a.ghost.LocationIn(s, left))
	}
	switch x := left.(type) {
	case *ast.PDeref:
		return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to pointer", rightGhost)
	case *ast.PIndexedExp:
		return scopedAppendMessages(
			sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to index expressions", rightGhost),
			sourcebase.ErrorMessage(left, "ghost error: ghost index are not permitted in index expressions", a.ghost.ResultIn(s, x.Index)))
	case *ast.PNamedOperand:
		return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost", rightGhost && !a.ghost.IdIn(s, x.Id))
	case *ast.PDot:
		if expr, _ := o.ambiguity.ExprOrTypeIn(s, x.Base); expr != nil {
			return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost location", rightGhost && !a.ghost.LocationIn(s, left))
		}
		p, _ := o.ambiguity.ResolveIn(s, x)
		if _, ok := p.(*ap.GlobalVariable); ok {
			return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to a global variable", rightGhost)
		}
		return sourcebase.ErrorMessage(left, "ghost error: selections on types are not assignable", true)
	case *ast.PBlankIdentifier:
		return sourcebase.NoMessages()
	default:
		panic(fmt.Sprintf("scala.MatchError: %T", left))
	}
}

func scopedGhostAssignDefault[L ast.PNode](wellSeparated sourcebase.ScopedEval[ast.PNode, bool],
	ghost sourcebase.ScopedEval[L, bool],
) func(*sourcebase.AttributeScope, bool, L) []sourcebase.Message {
	return func(s *sourcebase.AttributeScope, rightGhost bool, left L) []sourcebase.Message {
		if !wellSeparated(s, left) {
			return sourcebase.NoMessages()
		}
		return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost", rightGhost && !ghost(s, left))
	}
}

func (a scopedGhostAssignments) idIn(s *sourcebase.AttributeScope, exprs []ast.PExpression, lefts []ast.PIdnNode) []sourcebase.Message {
	return scopedGhostAssignTo(s, a.ghost.ResultTypingIn, scopedGhostAssignDefault(a.wellSeparated, a.ghost.IdIn), exprs, lefts)
}

func (a scopedGhostAssignments) paramIn(s *sourcebase.AttributeScope, exprs []ast.PExpression, lefts []ast.PParameter) []sourcebase.Message {
	return scopedGhostAssignTo(s, a.ghost.ResultTypingIn, scopedGhostAssignDefault(a.wellSeparated, a.parameter), exprs, lefts)
}
