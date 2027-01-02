// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:39-58,3670-3675,3812-3817,5158-5164;
// TypeInfoImpl.scala:24,74-76,162,166-174.
// Dormant concrete source queries. No public TypeInfo facade or lowering entry.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

// The source objects are the existing concrete published generation owners.
// These pure metadata queries do not create an attribution scope or force
// a retained lazy attribute. Return false on an unadmitted source domain;
// the eventual lowering must treat that as infrastructure failure, not an
// empty package, a missing import in the source, or a successful lowering.
func (t *TypeInfoImpl) scopedDesugarPackageGeneration(s *sourcebase.AttributeScope) (*info.ScopedTypeInfoGenerationID,bool) {
    if s==nil||t==nil||t.scopedOwner==nil{return nil,false}
    generation:=t.scopedOwner.cacheGeneration
    if !t.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
    return generation,true
}

// Desugar.scala:40 selects tree.root on the actual main context.
func (t *TypeInfoImpl) ScopedDesugarMainPackageIn(s *sourcebase.AttributeScope) (*ast.PPackage,bool) {
    if _,ok:=t.scopedDesugarPackageGeneration(s);!ok{return nil,false}
    pkg,ok:=t.Tree().Root().(*ast.PPackage)
    return pkg,ok&&pkg!=nil
}

// Source getTransitiveTypeInfos(includeThis=false).toSeq. No eager
// getTypeInfo/tree/position lookup in this phase: the source calls it in
// each sequential imported lowering body, after that body's timer starts.
func (t *TypeInfoImpl) ScopedDesugarImportedOwnersIn(s *sourcebase.AttributeScope) ([]*TypeInfoImpl,bool) {
    generation,ok:=t.scopedDesugarPackageGeneration(s)
    if !ok{return nil,false}
    return scopedDesugarImportedOwners(t,generation)
}

func(t *TypeInfoImpl)ScopedDesugarImportedOwnerListIn(s *sourcebase.AttributeScope)(SourceDesugarImportedOwnerList,bool){
    generation,ok:=t.scopedDesugarPackageGeneration(s)
    if !ok{return SourceDesugarImportedOwnerList{},false}
    return scopedDesugarImportedOwnerList(t,generation)
}

// Source getTypeInfo returns this, preserving the exact owner and its
// constructor's originalRoot (the rewritten package, not the earlier parse
// report). Its PackageClause, Info and Positions are the actual retained
// source fields. Neither copy nor recreate the PositionManager.
func (t *TypeInfoImpl) ScopedDesugarOriginalPackageIn(s *sourcebase.AttributeScope) (*ast.PPackage,bool) {
    generation,ok:=t.scopedDesugarPackageGeneration(s)
    if !ok{return nil,false}
    x,ok:=t.GetTypeInfo().(*TypeInfoImpl)
    if !ok||x!=t||!x.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
    pkg,ok:=x.Tree().OriginalRoot().(*ast.PPackage)
    return pkg,ok&&pkg!=nil
}

// registerPkgInitData accesses Map.apply with RegularImport(imp.importPath)
// separately for each original import occurrence, before translating that
// occurrence's importPres. This is a keyed lookup: no source Map iterator
// or compact-map bound is needed. Check the complete actual task-key witness;
// a missing key or unadmitted foreign owner must not register a precondition
// against a nil or substituted package.
func (t *TypeInfoImpl) ScopedDesugarImportedOriginalPackageIn(s *sourcebase.AttributeScope, imp ast.PImport) (*ast.PPackage,bool) {
    generation,ok:=t.scopedDesugarPackageGeneration(s)
    if !ok||imp==nil{return nil,false}
    source,ok:=t.scopedOwner.statsTaskProvenance.SourceDependencies()
    if !ok{return nil,false}
    target:=frontend.RegularImport{ImportPath:imp.ImportPath()}
    ext,found,known:=source.Get(target)
    if !known{return nil,false}
    if !found{panic(rt.NewNoSuchElementException("key not found: "+target.String()))}
    owner,ok:=ext.(*TypeInfoImpl)
    if !ok||!owner.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
    return owner.ScopedDesugarOriginalPackageIn(s)
}

// checkProgramInitContract maps dependentTypeInfo.values before constructing
// its package Set. Preserve source Map traversal and repeated owner/root
// occurrences, including the implicit builtin import. Return the mapped
// occurrence vector only: this is NOT the resulting Scala Set[PPackage].
// Distinct structurally equal roots and source Set hash/order are still an
// independent source collection prerequisite of the invariant filter.
func (t *TypeInfoImpl) ScopedDesugarDirectPackageRootsIn(s *sourcebase.AttributeScope) ([]*ast.PPackage,bool) {
    generation,ok:=t.scopedDesugarPackageGeneration(s)
    if !ok{return nil,false}
    direct,ok:=scopedStatsDirectOwners(t,generation)
    if !ok{return nil,false}
    roots:=make([]*ast.PPackage,0,len(direct))
    for _,owner:=range direct {
        x,ok:=owner.GetTypeInfo().(*TypeInfoImpl)
        if !ok||x!=owner||!x.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
        pkg,ok:=x.Tree().Root().(*ast.PPackage)
        if !ok||pkg==nil{return nil,false}
        roots=append(roots,pkg)
    }
    return roots,true
}

// Desugar.scala:3645–3652 obtains globalVarDeclsSortedByDeps from the
// actual TypeInfo, then lowers its ordered declarations. Reuse the
// published owner's existing program attr and dependency checker; no
// new cache, missing-context fallback, or different attribution scope.
func (t *TypeInfoImpl) ScopedDesugarGlobalDeclsSortedByDepsIn(s *sourcebase.AttributeScope,p *ast.PProgram) ([]*ast.PVarDecl,bool) {
    if _,ok:=t.scopedDesugarPackageGeneration(s);!ok||p==nil||t.scopedOwner.programImport==nil{return nil,false}
    return t.scopedOwner.programImport.GlobalVarDeclsSortedByDepsIn(s,p),true
}
