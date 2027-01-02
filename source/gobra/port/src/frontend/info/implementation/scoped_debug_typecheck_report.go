// Private request-bound debug thunk for the existing scoped TypeInfo owner.
// No owner installation or request lifetime is selected here.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// ScopedDebugTypeInfo is invoked by the actual lazy reporter callback, not
// by dispatch of an unconsumed message. The caller's original package is
// the subject, exactly as in Info.getDebugInfo; it is not the rewritten tree.
func (t *TypeInfoImpl) ScopedDebugTypeInfo(request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	o := t.requireScopedOwner()
	if request == nil || pkg == nil { util.Violation("scoped debug reporting requires its request and original package") }
	op, open := request.Begin(info.ScopedRequestReport)
	if !open { util.Violation("scoped debug report request is already sealed") }
	type completion struct {
		text string
		infrastructure *info.TypeCheckInfrastructureError
	}
	result := info.RunScopedRequestOperation(op, sourcebase.NewAttributeScope(), func(s *sourcebase.AttributeScope) completion {
		printer := info.NewScopedInfoDebugPrettyPrinter(t, func(id ast.PIdnNode) st.Regular {
			// Source TypeInfoImpl.regular is the Regular match on entity(id).
			// The printer's Try handles its ordinary non-regular failure.
			if r, ok := o.EntityIn(s, id).(st.Regular); ok { return r }
			util.Violation("found non-regular entity")
			return nil
		})
		text := printer.Format(pkg)
		// A source Try may catch an ordinary lookup failure. Fresh or
		// replayed technical evidence nevertheless belongs to this very
		// scope. Join it after the complete synchronous rendering, before
		// returning text to the reporter.
		return completion{text:text, infrastructure:scopedTechnicalFailureAfterJoin(s.ScopedTechnicalEvidence())}
	})
	if result.infrastructure != nil { panic(result.infrastructure) }
	return result.text
}
