// Final allocation-only publication of the single scoped owner for a
// fresh TypeInfo shell. Not called by any existing constructor.
package implementation

import (
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)

func (o *scopedLocalTypingOwner) commitScopedOwnerBeforeReturn(t *TypeInfoImpl,id *info.ScopedTypeInfoGenerationID) {
    // Check all readiness before assigning the pointer. In particular,
    // a legacy NewTypeInfoImpl has already attached its own ghost adapter
    // and cannot be retrofitted with a parallel scoped authority.
    if t==nil || t.GhostSeparation!=nil || t.scopedOwner!=nil || t.tree==nil || t.decorators==nil ||
        o==nil || o.assignability==nil || o.assignability.local!=t || o.ownerMonitor!=&t.scopedLazyMonitor || o.children==nil ||
        o.ghost==nil || o.ghost.separated.store==nil || o.ghost.locations==nil ||
        o.stmtWellDef.store==nil || o.specWellDef.store==nil ||
        o.checkErrors==nil || o.checkErrors.result==nil {
        util.Violation("cannot publish an incomplete or legacy-backed scoped TypeInfo")
    }
    o.bindTypeInfoGenerationBeforePublication(t,id)
    t.scopedOwner=o
}
