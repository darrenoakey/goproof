// Beside scoped_technical_evidence.go in sourcebase. Provides a boolean
// inspection of the current synchronous causal computation only.
package sourcebase

// ScopedOperationHasTechnicalEvidence reports this memo's descendant
// evidence, never older evidence on the parent/root scope. Use it
// inside a retained attribution computation before a success-only step.
func (s *AttributeScope) ScopedOperationHasTechnicalEvidence() bool {
    if s==nil || s.issueCurrent==nil {
        panic("technical frame status requires an active scoped computation")
    }
    return len(s.issueCurrent.items)!=0
}
