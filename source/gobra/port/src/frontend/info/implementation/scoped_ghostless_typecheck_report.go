// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala:398,421-423; GhostTyping.scala:244-292;
// GhostAssignability.scala:45-80,165-177; Enclosing.scala:66-67.
// Dormant, synchronous reporter projection; never a published TypeInfo.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info"
	gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedGhostPrinterClassifier struct {
	owner *scopedGhostOwner
	scope *sourcebase.AttributeScope
}

var _ gs.GhostClassifier = scopedGhostPrinterClassifier{}

func (q scopedGhostPrinterClassifier) IsMemberGhost(n ast.PMember) bool {
	return q.owner.MemberGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsStmtGhost(n ast.PStatement) bool {
	return q.owner.StmtGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsExprGhost(n ast.PExpression) bool {
	return q.owner.ExprGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) ExprGhostTyping(n ast.PExpression) gs.GhostType {
	return q.owner.ExprGhostTypingIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsTypeGhost(n ast.PType) bool {
	return q.owner.TypeGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsIdGhost(n ast.PIdnNode) bool {
	return q.owner.IdGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsParamGhost(n ast.PParameter) bool {
	return q.owner.locations.ParamIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsGhostLocation(n ast.PExpression) bool {
	return q.owner.GhostLocationIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsStructClauseGhost(n ast.PStructClause) bool {
	return q.owner.StructClauseGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsInterfaceClauseGhost(n ast.PInterfaceClause) bool {
	return q.owner.InterfaceClauseGhostIn(q.scope, n)
}
func (q scopedGhostPrinterClassifier) IsExprPure(n ast.PExpression) bool {
	return q.owner.ExprPureIn(q.scope, n)
}

func (q scopedGhostPrinterClassifier) ExpectedReturnGhostTyping(n *ast.PReturn) gs.GhostType {
	// Source requires the separately retained enclosingCodeRootWithResult
	// attribute, not the optional tryEnclosingCodeRootWithResult relation.
    result:=q.owner.enclosingCodeRootWithResult.ApplyIn(q.scope,n).GetResult()
    return gs.ScopedSourceGhostMapParameters(result.Outs,q.IsParamGhost)
}

func (q scopedGhostPrinterClassifier) ExpectedClosureSpecArgGhostTyping(spec *ast.PClosureSpecInstance) gs.GhostType {
	g := scopedGhostRemaining{locations: q.owner.locations}
	args, _ := g.closureSpecGhostSignatureIn(q.scope, spec)
	return args
}

func (q scopedGhostPrinterClassifier) ExpectedArgGhostTyping(n *ast.PInvoke) gs.GhostType {
	locations := q.owner.locations
	base, typ := locations.o.ambiguity.ExprOrTypeIn(q.scope, n.Base)
	pattern, defined := locations.o.ambiguity.ResolveIn(q.scope, n)
	if defined && base == nil && typ != nil {
		if _, ok := pattern.(*ap.Conversion); ok {
			return gs.ScopedSourceNotGhost()
		}
	} else if defined && base != nil {
		switch call := pattern.(type) {
		case *ap.FunctionCall:
			return locations.CalleeArgsIn(q.scope,call)
		case *ap.ClosureCall:
			return q.ExpectedClosureSpecArgGhostTyping(call.MaybeSpec().Get())
		case *ap.PredicateCall:
			return gs.ScopedSourceIsGhost()
		}
	}
	// Match the existing native diagnostic projection: Pattern has no
	// general Scala product String representation in this port.
	side := fmt.Sprintf("Left(%v)", base)
	if base == nil { side = fmt.Sprintf("Right(%v)", typ) }
	resolved := "None"
	if defined { resolved = fmt.Sprintf("Some(%T)", pattern) }
	util.Violation(fmt.Sprintf("expected conversion, function call, or predicate call, but got (%s,%s)", side, resolved))
	return nil
}

// Called only if an actual lazy success-message callback asks to erase ghost
// code. Neither constructing this callback nor inspecting its message runs
// any attribution. The renderer and its scoped classifier remain on this
// synchronous operation's stack, never on a published TypeInfo or reporter.
func (t *TypeInfoImpl) ScopedErasedGhostCode(request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	if request == nil || pkg == nil { util.Violation("scoped ghost erasing requires its request and original package") }
	owner := t.requireScopedOwner().requireGhostOwner()
	op, open := request.Begin(info.ScopedRequestReport)
	if !open { util.Violation("scoped ghost erasing request is already sealed") }
	return info.RunScopedRequestOperation(op, sourcebase.NewAttributeScope(), func(s *sourcebase.AttributeScope) string {
		classifier := scopedGhostPrinterClassifier{owner:owner, scope:s}
		text := gs.FormatScopedGhostLess(classifier,pkg)
		if err := scopedTechnicalFailureAfterJoin(s.ScopedTechnicalEvidence()); err != nil { panic(err) }
		return text
	})
}
