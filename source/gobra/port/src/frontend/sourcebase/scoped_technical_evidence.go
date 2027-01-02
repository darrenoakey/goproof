// Source-only request provenance for synchronous scoped attribution.
package sourcebase

import "weak"

type ScopedTechnicalIssueKind uint8
const ScopedClosureProofComparisonUnknown ScopedTechnicalIssueKind = 1

// Weak occurrence identity is not structural AST equality. Holding memo
// evidence must not turn its receiver's weak key into a strong reference.
type ScopedTechnicalEvidence struct {
	Kind ScopedTechnicalIssueKind
	node weak.Pointer[AttributeNode]
}

// MatchesOccurrence checks the live monitor identity without exposing the
// weak pointer or retaining its referent. A nil/collected node cannot match.
func (e ScopedTechnicalEvidence) MatchesOccurrence(n *AttributeNode) bool {
	return n!=nil && e.node.Value()==n
}

type scopedTechnicalFrame struct {
	items []ScopedTechnicalEvidence
	seen map[ScopedTechnicalEvidence]struct{}
}
func (f *scopedTechnicalFrame) add(e ScopedTechnicalEvidence) {
	if f.seen==nil { f.seen=make(map[ScopedTechnicalEvidence]struct{}) }
	if _,seen:=f.seen[e]; seen { return }
	f.seen[e]=struct{}{}
	f.items=append(f.items,e)
}

type scopedCachedValue[U any] struct {
	value U
	issues []ScopedTechnicalEvidence
}

func (s *AttributeScope) RecordScopedTechnicalIssue(kind ScopedTechnicalIssueKind,n *AttributeNode) {
	if s==nil || kind!=ScopedClosureProofComparisonUnknown || n==nil {
		panic("invalid scoped technical attribution event")
	}
	s.addScopedTechnicalIssue(ScopedTechnicalEvidence{Kind:kind,node:weak.Make(n)})
}

func (s *AttributeScope) addScopedTechnicalIssue(e ScopedTechnicalEvidence) {
	if s.issueCurrent!=nil { s.issueCurrent.add(e); return }
	s.issueRoot.add(e)
}
func (s *AttributeScope) replayScopedTechnicalIssues(items []ScopedTechnicalEvidence) {
	for _,e:=range items { s.addScopedTechnicalIssue(e) }
}

// CurrentScopedTechnicalIssues is a copied snapshot of the operation that is
// still open on this token (the frame RecordScopedTechnicalIssue writes to).
// It lets a join that itself runs inside a scoped operation read what that
// operation recorded so far, without closing it. Nil when no operation is open.
func (s *AttributeScope) CurrentScopedTechnicalIssues() []ScopedTechnicalEvidence {
	if s==nil || s.issueCurrent==nil { return nil }
	return append([]ScopedTechnicalEvidence(nil),s.issueCurrent.items...)
}

// Copied, monotone snapshot of completed operations on this exact token. The
// production caller must join every token involved, outside attribute locks.
func (s *AttributeScope) ScopedTechnicalEvidence() []ScopedTechnicalEvidence {
	if s==nil || s.issueCurrent!=nil { panic("technical evidence requires a completed scoped operation") }
	return append([]ScopedTechnicalEvidence(nil),s.issueRoot.items...)
}

func captureScopedTechnicalIssues[U any](s *AttributeScope, compute func() U) (U,[]ScopedTechnicalEvidence) {
	parent:=s.issueCurrent
	var frame scopedTechnicalFrame
	s.issueCurrent=&frame
	defer func() {
		s.issueCurrent=parent
		// Preserve evidence on both success and panic; existing memo publish
		// remains conditional on the successful return of the computation.
		s.replayScopedTechnicalIssues(frame.items)
	}()
	value:=compute()
	return value,frame.items
}
