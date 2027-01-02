// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala:329-337; TypeInfoImpl.scala:24,72-76.
// Private allocation of the concrete source owner, not its publication.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)

// The exact tree/metadata shell and its one attributed owner are held
// together by the eventual constructor until the remaining source
// producers are allocated. Allocation alone does not give a caller a
// published TypeInfo or certify semantic coverage.
type scopedUnpublishedOwner struct {
    generation *info.ScopedTypeInfoGenerationID
    shell *TypeInfoImpl
    owner *scopedLocalTypingOwner
}

// This is the allocation part of the actual generation factory: the
// caller already owns the rewritten GoTree and successful dependencies.
// The actual source member-order producers are retained by the owner.
// Allocation alone is not evidence of their complete source coverage.
func allocateScopedUnpublishedOwner(generation *info.ScopedTypeInfoGenerationID, tree info.GoTree,
    deps map[frontend.AbstractImport]info.ExternalTypeInfo, isMainContext bool, cfg frontend.Config,
    provenance *info.ScopedRewrittenTaskProvenance,
) scopedUnpublishedOwner {
    if generation==nil || tree==nil {
        util.Violation("scoped TypeInfo allocation requires its actual tree and generation")
    }
    root, ok:=tree.OriginalRoot().(*ast.PPackage)
    if !ok || root==nil { util.Violation("scoped TypeInfo requires the actual rewritten package root") }
    if !provenance.MatchesRewrittenPackage(root) || !scopedSourceDependencyProjectionMatches(provenance,deps,generation) {
        util.Violation("scoped TypeInfo allocation requires its actual task dependency provenance")
    }

    // Exactly the ordinary Scala source constructor's tree, dependency
    // contexts, main flag, config and Decorators. No legacy ghost adapter.
    shell:=newTypeInfoShell(tree,deps,isMainContext,frontendConfigAdapter{cfg:cfg})
    // The reviewed lazy relation accessors retain the shell's actual
    // relation owner without forcing its Parent/Child/LastChild on entry.
    owner:=newScopedLocalTypingOwner(shell)
    if owner==nil || owner.ownerMonitor!=&shell.scopedLazyMonitor ||
        owner.assignability==nil || owner.assignability.local!=shell ||
        owner.imports==nil || owner.imports.t!=shell ||
        shell.GhostSeparation!=nil || shell.scopedOwner!=nil {
        util.Violation("scoped TypeInfo allocation lost its own unpublished concrete owner")
    }

    // Bind once on this unpublished owner. Never retrofit a cached or
    // already published TypeInfo with a later request's task identity.
    owner.statsTaskProvenance=provenance

    // The named source constructor below owns the actual publication
    // boundary. Allocation itself does not publish or run an attribute.
    return scopedUnpublishedOwner{generation:generation,shell:shell,owner:owner}
}

// NewScopedSourceTypeInfoImpl is the named allocation-only constructor
// for the dormant actual Info.scala:329–337 factory. The context owns the
// rewrite, successful dependency Map and fresh GoTree; this constructor
// creates exactly one shell/owner, binds its generation domains, then
// assigns the owner pointer before the fresh result can escape.
// Constructor shape/readiness is not source semantic parity. The active
// ordinary constructor remains untouched; no legacy facade or fallback
// is installed. Only the reviewed scoped query roots may use this owner.
func NewScopedSourceTypeInfoImpl(generation *info.ScopedTypeInfoGenerationID,tree info.GoTree,
    deps map[frontend.AbstractImport]info.ExternalTypeInfo,isMainContext bool,cfg frontend.Config,
    provenance *info.ScopedRewrittenTaskProvenance,
) info.TypeInfoImpl {
    allocated:=allocateScopedUnpublishedOwner(generation,tree,deps,isMainContext,cfg,provenance)
    allocated.owner.commitScopedOwnerBeforeReturn(allocated.shell,allocated.generation)
    return allocated.shell
}
