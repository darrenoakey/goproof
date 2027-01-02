// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Desugar.scala45–54 actual source List.map following Set.toSeq.
// Scala 2.13.18 List source Apache License 2.0; notice/hold retained.
package desugar
import(
    "time"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
)
type sourceImportedPackageCell struct{head *desugaredPackage;tail *sourceImportedPackageCell}
func sourceMapImportedPackages(q desugarRootPackageQueries,ti info.TypeInfo,collector *packageInitSpecCollector,scopedCollector *scopedPackageInvariantCollector,elapsed *int64)*sourceImportedPackageCell{
    a:=q.attribution
    owners,known:=a.owner(ti).ScopedDesugarImportedOwnerListIn(a.scope)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"transitive imported source owner List"})}
    var first,last *sourceImportedPackageCell
    if !owners.Each(func(ext *implementation.TypeInfoImpl){
        start:=time.Now()
        impInfo,imp:=q.importedPackage(ext)
        d:=newDesugarerForSource(impInfo,collector,a,scopedCollector)
        // Actual Tuple2 before original duration callback and map cell.
        result:=&desugaredPackage{d,d.packageD(imp,true,acceptAllMembers)}
        *elapsed+=time.Since(start).Milliseconds()
        c:=&sourceImportedPackageCell{head:result}
        if first==nil{first=c}else{last.tail=c};last=c
    }){panic(scopedLoweringAttributionUnavailable{stage:"source imported package List.map"})}
    return first
}
func sourceImportedPackageValues(list *sourceImportedPackageCell)[]desugaredPackage{
    var out []desugaredPackage
    for c:=list;c!=nil;c=c.tail{out=append(out,*c.head)}
    return out
}
