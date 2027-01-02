// Concrete read-only constructor readiness check; never a validation proof.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)

// Generation identity is bound once on the same ordinary owner after its
// actual Errors and ghost producers exist, before t.scopedOwner publication.
func (o *scopedLocalTypingOwner) bindTypeInfoGenerationBeforePublication(t *TypeInfoImpl,id *info.ScopedTypeInfoGenerationID) {
    if id==nil || t==nil || t.GhostSeparation!=nil || t.scopedOwner!=nil || o.cacheGeneration!=nil ||
        o.assignability==nil || o.assignability.local!=t || o.checkErrors==nil || o.demands==nil || o.localImplementationProofs==nil || o.statsTaskProvenance==nil ||
        o.receiverSets==nil || o.receiverSets.preparedNameDomain!=nil || o.methodSets==nil || o.methodSets.preparedNameDomain!=nil || id.PreparedMemberNameDomain()==nil ||
        o.dataMembers==nil || o.dataMembers.preparedStructNameDomain!=nil || id.PreparedStructNameDomain()==nil ||
        o.dataMembers.preparedAdtNameDomain!=nil || id.PreparedAdtNameDomain()==nil ||
        o.dataMembers.preparedAdtConstructorNameDomain!=nil || id.PreparedAdtConstructorNameDomain()==nil ||
        o.members==nil || o.members.domainFunction==nil || o.members.preparedDomainNameDomain!=nil || id.PreparedDomainNameDomain()==nil ||
        o.members.adtConstructor==nil || o.members.adtConstructor!=o.dataMembers.adtConstructor {
        util.Violation("scoped TypeInfo cache generation must bind once before owner publication")
    }
    if t.tree==nil { util.Violation("scoped TypeInfo publication requires its actual rewritten tree") }
    root,ok:=t.tree.OriginalRoot().(*ast.PPackage)
    if !ok||!o.statsTaskProvenance.MatchesRewrittenPackage(root)||
        !scopedSourceDependencyProjectionMatches(o.statsTaskProvenance,t.dependentTypeInfo,id) {
        util.Violation("scoped TypeInfo publication requires its exact bound task rewrite")
    }
    o.receiverSets.preparedNameDomain=id.PreparedMemberNameDomain()
    o.methodSets.preparedNameDomain=id.PreparedMemberNameDomain()
    o.dataMembers.preparedStructNameDomain=id.PreparedStructNameDomain()
    o.dataMembers.preparedAdtNameDomain=id.PreparedAdtNameDomain()
    o.dataMembers.preparedAdtConstructorNameDomain=id.PreparedAdtConstructorNameDomain()
    o.members.preparedDomainNameDomain=id.PreparedDomainNameDomain()
    o.cacheGeneration=id
}

// A factory must match the exact supplied tree object. Nil tree is a
// generation-only check on an already published dependency.
// No attribute evaluation, new scope, wrapper, registry, or fallback.
func (t *TypeInfoImpl) ScopedTypeInfoReadyFor(id *info.ScopedTypeInfoGenerationID,tree info.GoTree) bool {
    if t==nil || id==nil || t.GhostSeparation!=nil || t.tree==nil || (tree!=nil && t.tree!=tree) || t.scopedOwner==nil { return false }
    o:=t.scopedOwner
    root,ok:=t.tree.OriginalRoot().(*ast.PPackage)
    if !ok || !o.statsTaskProvenance.MatchesRewrittenPackage(root) ||
        !scopedSourceDependencyProjectionMatches(o.statsTaskProvenance,t.dependentTypeInfo,id) { return false }
    return o.cacheGeneration==id && id.PreparedMemberNameDomain()!=nil &&
        o.receiverSets!=nil && o.receiverSets.preparedNameDomain==id.PreparedMemberNameDomain() &&
        o.methodSets!=nil && o.methodSets.preparedNameDomain==id.PreparedMemberNameDomain() &&
        o.dataMembers!=nil && id.PreparedStructNameDomain()!=nil && o.dataMembers.preparedStructNameDomain==id.PreparedStructNameDomain() &&
        id.PreparedAdtNameDomain()!=nil && o.dataMembers.preparedAdtNameDomain==id.PreparedAdtNameDomain() &&
        id.PreparedAdtConstructorNameDomain()!=nil && o.dataMembers.preparedAdtConstructorNameDomain==id.PreparedAdtConstructorNameDomain() &&
        o.members!=nil && o.members.domainFunction!=nil && id.PreparedDomainNameDomain()!=nil && o.members.preparedDomainNameDomain==id.PreparedDomainNameDomain() &&
        o.members.adtConstructor!=nil && o.members.adtConstructor==o.dataMembers.adtConstructor && o.assignability!=nil && o.assignability.local==t &&
        o.ownerMonitor==&t.scopedLazyMonitor && o.children!=nil && o.ghost!=nil &&
        o.ghost.separated.store!=nil && o.ghost.locations!=nil &&
        o.stmtWellDef.store!=nil && o.specWellDef.store!=nil &&
        o.demands!=nil && o.localImplementationProofs!=nil && o.checkErrors!=nil && o.checkErrors.result!=nil
}

// Fresh factory check only: cache hits keep their first source task witness.
func (t *TypeInfoImpl) ScopedTypeInfoTaskProvenanceFor(p *info.ScopedRewrittenTaskProvenance) bool {
    return t!=nil && t.scopedOwner!=nil && p!=nil && t.scopedOwner.statsTaskProvenance==p
}
