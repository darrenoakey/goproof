// Private TypeInfo owner allocation and TypeCheck-only evidence admission.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// Constructor-only bind. The actual member attribute still depends on the
// integrator supplying a total ordered proof producer (not our bounded
// source-only adapters). The single owner monitor and rewritten tree are
// already fixed by the ordinary constructor.
// The ordinary constructor now builds o.checkErrors itself (it owns `member` and
// `finish`), so this no longer constructs a second carrier. It is the pre-publication
// ASSERTION: the one carrier exists, is bound to this very owner, and nothing is
// published twice. Reconstructing here would duplicate the single Errors memo.
func (o *scopedLocalTypingOwner) bindErrorsBeforePublication(t *TypeInfoImpl,
    member ScopedWellDefinedness[ast.PMember],finish scopedFinishImplementationProofs,
) {
    if t==nil || t.scopedOwner!=nil || o.assignability==nil || o.assignability.local!=t ||
        o.checkErrors==nil || o.checkErrors.result==nil || o.ownerMonitor==nil || member.store==nil || finish==nil {
        util.Violation("scoped Errors must be bound once on its own owner before publication")
    }
}

// No legacy choice. Only a CheckSources with an actual scoped type-check
// request may call this on its fully published concrete owner.
func (t *TypeInfoImpl) ScopedTypeCheckMessages(request *info.ScopedRequestEvidence) []sourcebase.Message {
    o:=t.requireScopedOwner()
    if request==nil || o.checkErrors==nil {
        util.Violation("scoped TypeCheck requires request-local evidence and the retained Errors owner")
    }
    operation,open:=request.Begin(info.ScopedRequestTypeCheck)
    if !open { util.Violation("scoped TypeCheck request is already sealed") }
    completion:=evaluateScopedTypeCheckErrors(o.checkErrors,operation)
    if completion.infrastructure!=nil {
        // Existing Job/Future transfer path; do not publish a semantic
        // failure/success or return a verifier diagnostic for this outcome.
        panic(completion.infrastructure)
    }
    return append([]sourcebase.Message(nil),completion.result.errors...)
}
