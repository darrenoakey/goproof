// Private source-only type-check root for actual scoped Errors construction.
// It does not switch CheckSources, alter reporter behavior, or publish TypeInfo.
package implementation

import (
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
)

type scopedTypeCheckErrorsCompletion struct {
    result scopedErrorsResult
    infrastructure *info.TypeCheckInfrastructureError
}

// Called only at the actual TypeCheck job owner, after dependent futures
// have joined according to CheckSources dependency and semantic policy.
// An already reserved operation belongs to this exact request and phase.
func evaluateScopedTypeCheckErrors(check *scopedErrors,op *info.ScopedRequestOperation) scopedTypeCheckErrorsCompletion {
    if check==nil || op==nil { panic("scoped type-check Errors requires a bound owner and reserved request operation") }
    return info.RunScopedRequestOperation(op,sourcebase.NewAttributeScope(),func(s *sourcebase.AttributeScope) scopedTypeCheckErrorsCompletion {
        result:=check.ResultIn(s)
        // ResultIn returned from the synchronous retained memo; the scope
        // has received fresh or replayed evidence, including foreign calls.
        failure:=scopedTechnicalFailureAfterJoin(s.ScopedTechnicalEvidence())
        if result.unresolved && failure==nil { panic("scoped Errors technical disposition without causal evidence") }
        return scopedTypeCheckErrorsCompletion{result:result,infrastructure:failure}
    })
}
