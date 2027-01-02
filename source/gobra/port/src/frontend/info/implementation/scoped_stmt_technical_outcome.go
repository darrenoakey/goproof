// Private source donor for a technical outcome, distinct from Gobra diagnostics.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

type scopedStmtTechnicalKind uint8

const scopedClosureComparisonUnresolved scopedStmtTechnicalKind = 1

type scopedStmtTechnicalIssue struct {
	Kind scopedStmtTechnicalKind
	Proof *ast.PClosureImplProof
}

// scopedStmtTechnicalValidity is memoized by the single real statement
// well-definedness cache. It prevents semantic continuation but creates no
// semantic diagnostic; a separate mandatory typed sink reports the blocker.
type scopedStmtTechnicalValidity struct {
	validityMessagesMarker
	Issue scopedStmtTechnicalIssue
}

func (scopedStmtTechnicalValidity) Valid() bool { return false }
func (scopedStmtTechnicalValidity) Out() []sourcebase.Message { return sourcebase.NoMessages() }

// scopedClosureProofStmtCheck wraps only the local dispatch compute, never a
// second cache and never a public root evaluator. The owner sink must be durable
// across cached queries and consumed after joining verification and diagnostics.
func scopedClosureProofStmtCheck(
	proofRule *scopedClosureImplProofRule,
	// The recorder receives the evaluating scope: the scope IS the request token.
	// A recorder without it could not tell which request's root to report to.
	record func(*sourcebase.AttributeScope, scopedStmtTechnicalIssue),
	next sourcebase.ScopedEval[ast.PStatement, ValidityMessages],
) sourcebase.ScopedEval[ast.PStatement, ValidityMessages] {
	if proofRule==nil || record==nil || next==nil {
		panic("technical closure proof channel requires rule, recorder, and local dispatcher")
	}
	return func(s *sourcebase.AttributeScope,n ast.PStatement) ValidityMessages {
		p,ok:=n.(*ast.PClosureImplProof)
		if !ok { return next(s,n) }
		result:=proofRule.checkIn(s,p)
		if result.known { return LocalMessages{Messages:result.messages} }
		issue:=scopedStmtTechnicalIssue{Kind:scopedClosureComparisonUnresolved,Proof:p}
		s.RecordScopedTechnicalIssue(sourcebase.ScopedClosureProofComparisonUnknown,p.AttributeNode())
		record(s,issue)
		return scopedStmtTechnicalValidity{Issue:issue}
	}
}
