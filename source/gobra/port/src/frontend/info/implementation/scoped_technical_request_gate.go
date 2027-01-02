// Private typed gate over snapshots captured on the original checking tokens.
package implementation

import (
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/sourcebase"
)

// Requires an affirmative caller-owned join. Never pass a live AttributeScope
// between goroutines: snapshot each on its actual owning synchronous stack.
func scopedTechnicalFailureAfterJoin(snapshots ...[]sourcebase.ScopedTechnicalEvidence) *info.TypeCheckInfrastructureError {
	if len(snapshots)==0 { panic("technical gate requires completed checking snapshots") }
	seen:=make(map[sourcebase.ScopedTechnicalEvidence]struct{})
	for _,snapshot:=range snapshots {
		for _,e:=range snapshot { seen[e]=struct{}{} }
	}
	if len(seen)==0 { return nil }
	return &info.TypeCheckInfrastructureError{Count:len(seen)}
}
