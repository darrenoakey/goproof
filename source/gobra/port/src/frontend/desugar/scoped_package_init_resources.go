// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:3606-3614,3670-3699,3715-3718,3765,4365-4368,
// 5464-5500. Scala 2.13.18 Iterable.groupMap and mutable.HashMap.
// Dormant exact collector source, no lowering or public activation.
package desugar

import (
    "slices"
    "unicode/utf8"

    in "gobra-direct/ast/ast_internal"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)

// registerPkgInitData selects the exact imported package BEFORE lowering
// importPres. Carry that actual result until the following registration;
// never lookup again after specificationD or reconstruct it by package id.
// This private synchronous value retains no scope and cannot manufacture
// a target from an arbitrary AST root.
type scopedImportPreconditionTarget struct {
    collector *scopedPackageInvariantCollector
    pkg *ast.PPackage
}

func (c *scopedPackageInvariantCollector) prepareImportPreconditionTarget(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl,imp ast.PImport) (scopedImportPreconditionTarget,bool) {
    if c==nil||s==nil||!owner.ScopedTypeInfoReadyFor(c.generation,nil){return scopedImportPreconditionTarget{},false}
    pkg,ok:=owner.ScopedDesugarImportedOriginalPackageIn(s,imp)
    if !ok||!admittedScopedPackageProduct(pkg){return scopedImportPreconditionTarget{},false}
    return scopedImportPreconditionTarget{collector:c,pkg:pkg},true
}

func (c *scopedPackageInvariantCollector) registerImportPresFromPkgUnderVerification(target scopedImportPreconditionTarget,pres []in.Assertion) bool {
    if c==nil||target.collector!=c||!admittedScopedPackageProduct(target.pkg){return false}
    c.importPreconditions=append(c.importPreconditions,importPreconditions{pkg:target.pkg,pres:slices.Clone(pres)})
    return true
}

// Source importPreconditions.groupMap(_._1)(_._2), then Map.map
// flattening each grouped Vector[Vector[Assertion]]. Use the actual
// mutable HashMap grouping traversal and subsequent immutable Map
// factory and callback order, not insertion, path or sorted order.
func (c *scopedPackageInvariantCollector) getImportsFromPkgUnderVerification() (scalachamp.Map[*ast.PPackage,[]in.Assertion],bool) {
    var zero scalachamp.Map[*ast.PPackage,[]in.Assertion]
    if c==nil{return zero,false}
    groupedOps,ok:=scalachamp.NewMapOps(c.roots,
        func([][]in.Assertion,[][]in.Assertion)(bool,bool){return false,false})
    if !ok{return zero,false}
    grouped,ok:=scalachamp.GroupMapVector(c.importPreconditions,groupedOps,
        func(entry importPreconditions)(*ast.PPackage,bool){
            return entry.pkg,admittedScopedPackageProduct(entry.pkg)
        },
        func(entry importPreconditions)([]in.Assertion,bool){return entry.pres,true})
    if !ok{return zero,false}

    // Source StrictOptimizedMapOps.map uses the actual mapFactory builder.
    // Every group key is already unique; flatten each value in its source
    // iteration order before adding that key/result to the new builder.
    resultOps,ok:=scalachamp.NewMapOps(c.roots,
        func([]in.Assertion,[]in.Assertion)(bool,bool){return false,false})
    if !ok{return zero,false}
    result,ok:=scalachamp.NewMapBuilder(resultOps,grouped.Factory())
    if !ok{return zero,false}
    if !grouped.Each(func(entry scalachamp.MapEntry[*ast.PPackage,[][]in.Assertion])bool{
        flattened:=make([]in.Assertion,0)
        for _,pres:=range entry.Value{flattened=append(flattened,pres...)}
        return result.Add(entry.Key,flattened)
    }){return zero,false}
    return result.Result(),true
}

// Pinned default Unix JDK21 paths on the reviewed non-NUL ASCII
// subdomain. Construct the source Path first, resolve, then normalize;
// do not use filepath.Clean/Join or turn an unknown provider/encoding
// into a plausible path. Broader Unicode and invalid-path exceptions
// are still unadmitted before any future scoped root selection.
func scopedFriendPath(base,path string) (*rt.Path,bool) {
    parent:=rt.NewPath(base)
    if equal,known:=rt.SourceDefaultUnixPathEqual(parent,parent);!known||!equal{return nil,false}
    // Validate raw operand bytes without allocating a second child Path;
    // Resolve(String) constructs the source child once.
    for i:=0;i<len(path);i++{if path[i]==0||path[i]>0x7f{return nil,false}}
    result:=parent.Resolve(path).Normalize()
    if equal,known:=rt.SourceDefaultUnixPathEqual(result,result);!known||!equal{return nil,false}
    return result,true
}

// Source's friend path is already resolved and normalized by the complete
// preceding map of friend clauses in registerPkgInitData. This collector
// receives that path string, not a guessed replacement for JVM Path.resolve.
// The caller still has to perform all that source map before registrations.
func (c *scopedPackageInvariantCollector) registerResourcesForFriends(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl,src *ast.PPackage,dst string,res in.Assertion) bool {
    if c==nil||s==nil||!owner.ScopedTypeInfoReadyFor(c.generation,nil)||!utf8.ValidString(dst){return false}
    actual,ok:=owner.ScopedDesugarOriginalPackageIn(s)
    if !ok||actual!=src||!admittedScopedPackageProduct(src){return false}
    c.friendClauses=append(c.friendClauses,friendClause{src:src,path:dst,assertion:res})
    return true
}

type scopedFriendResourceFromSrc struct {path string; assertion in.Assertion}
type scopedFriendResourceForDst struct {pkg *ast.PPackage; assertion in.Assertion}

// The production source caller receives its pkg from the grouped import
// preconditions. Admit only the actual retained package occurrences; use
// structural equality for the friend predicate, never native pointer-key
// equality. All filter predicates run before the pair projection.
func (c *scopedPackageInvariantCollector) getFriendResourcesFromSrc(pkg *ast.PPackage) ([]scopedFriendResourceFromSrc,bool) {
    if c==nil||!admittedScopedPackageProduct(pkg){return nil,false}
    retained:=false
    for _,entry:=range c.importPreconditions{if entry.pkg==pkg{retained=true;break}}
    if !retained{return nil,false}
    var filtered []friendClause
    for _,entry:=range c.friendClauses{
        equal,known:=scopedPackageProductEqual(entry.src,pkg)
        if !known{return nil,false}
        if equal{filtered=append(filtered,entry)}
    }
    result:=make([]scopedFriendResourceFromSrc,0,len(filtered))
    for _,entry:=range filtered{result=append(result,scopedFriendResourceFromSrc{path:entry.path,assertion:entry.assertion})}
    return result,true
}

// The destination comparison is Scala String equality in the admitted
// valid UTF-8 source domain, not path normalization or package equality.
func (c *scopedPackageInvariantCollector) getFriendResourcesForDst(uniquePkgPath string) ([]scopedFriendResourceForDst,bool) {
    if c==nil||!utf8.ValidString(uniquePkgPath){return nil,false}
    var filtered []friendClause
    for _,entry:=range c.friendClauses{
        if entry.path==uniquePkgPath{filtered=append(filtered,entry)}
    }
    result:=make([]scopedFriendResourceForDst,0,len(filtered))
    for _,entry:=range filtered{result=append(result,scopedFriendResourceForDst{pkg:entry.src,assertion:entry.assertion})}
    return result,true
}

// generateMainFuncProofObligation uses all nondup invariants, in the
// actual retained source Map.values order, independent of import filtering.
func (c *scopedPackageInvariantCollector) allNonDupPkgInvariants() ([]in.Assertion,bool) {
    if c==nil{return nil,false}
    out:=make([]in.Assertion,0)
    if !c.nonDupPkgInvs.Each(func(entry scalachamp.MapEntry[*ast.PPackage,[]in.Assertion])bool{
        out=append(out,entry.Value...)
        return true
    }){return nil,false}
    return out,true
}

// POpenDupPkgInv uses info.tree.originalRoot then Map.get(currPkg).get.
// Unknown source key equality remains technical, while a known absent key
// raises the source None.get. Return a copied Vector of actual assertions.
func (c *scopedPackageInvariantCollector) dupPkgInvariantsForOwner(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl) ([]in.Assertion,bool) {
    if c==nil||s==nil||!owner.ScopedTypeInfoReadyFor(c.generation,nil){return nil,false}
    pkg,ok:=owner.ScopedDesugarOriginalPackageIn(s)
    if !ok||!admittedScopedPackageProduct(pkg){return nil,false}
    invs,found,known:=c.dupPkgInvs.Get(pkg)
    if !known{return nil,false}
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    return slices.Clone(invs),true
}
