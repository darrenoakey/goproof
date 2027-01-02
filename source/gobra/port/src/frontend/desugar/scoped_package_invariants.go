// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Ast.scala:43-52,73,97,838; Source.scala:30-45;
// Parser.scala:300-343,467,515,633; Desugar.scala:3812-3817,5446-5462.
// Scala 2.13.18 immutable Map0-4 filterImpl and SetBuilderImpl.
// Dormant actual package-invariant collector and imported-invariant query.
package desugar

import (
    "unicode/utf8"

    in "gobra-direct/ast/ast_internal"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)

// Only retained roots of the actual source generation enter this
// collection. Use the now available exact original AST constructor product
// equality/hash and shared legal ordinary PositionManager/NumBase identity
// witness. Distinct native AST pointers are not source key inequality.
// Exceptional source numeric hash support-boundaries remain technical.
func admittedScopedPackageProduct(p *ast.PPackage) bool {
    if p==nil||p.PackageClause==nil||p.PackageClause.ID==nil||p.Positions==nil||p.Info==nil||
        !utf8.ValidString(p.PackageClause.ID.Name)||!utf8.ValidString(p.Info.ID()){return false}
    for _,prog:=range p.Programs.Values(){if prog==nil{return false}}
    return true
}

func scopedPackageProductEqual(a,b *ast.PPackage) (bool,bool) {
    if !admittedScopedPackageProduct(a)||!admittedScopedPackageProduct(b){return false,false}
    return ast.ScopedAstExactProductEqual(a,b)
}

type scopedPackageInvariantCollector struct {
    generation *info.ScopedTypeInfoGenerationID
    roots *scalachamp.Ops[*ast.PPackage]
    nonDupPkgInvs scalachamp.Map[*ast.PPackage,[]in.Assertion]
    dupPkgInvs scalachamp.Map[*ast.PPackage,[]in.Assertion]
    importPreconditions []importPreconditions
    friendClauses []friendClause
}

func newScopedPackageInvariantCollector(generation *info.ScopedTypeInfoGenerationID) (*scopedPackageInvariantCollector,bool) {
    if generation==nil{return nil,false}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    roots,ok:=scalachamp.NewOps(func(p *ast.PPackage)(uint32,bool){
        if !admittedScopedPackageProduct(p){return 0,false}
        return domain.Hash(p)
    },scopedPackageProductEqual,
        func(a,b *ast.PPackage)(bool,bool){return a==b,a!=nil&&b!=nil})
    if !ok{return nil,false}
    // Register only after source duplicate assertions; actual updates add
    // absent keys. No existing value-reference identity is needed, even
    // in a promoted HashMap. Do not guess Scala Vector identity.
    maps,ok:=scalachamp.NewMapOps(roots,func([]in.Assertion,[]in.Assertion)(bool,bool){return false,false})
    if !ok{return nil,false}
    dup,ok:=scalachamp.EmptyMap(maps,scalachamp.SmallMapFactory)
    if !ok{return nil,false}
    nonDup,ok:=scalachamp.EmptyMap(maps,scalachamp.SmallMapFactory)
    if !ok{return nil,false}
    return &scopedPackageInvariantCollector{generation:generation,roots:roots,nonDupPkgInvs:nonDup,dupPkgInvs:dup},true
}

// Source registerPkgInvariants receives the actual lowered assertions;
// preserve short-circuit duplicate check (nonDup, then dup), partitionMap
// order and immutable Map.updated (dup then nonDup). The source constructor
// root is the package argument actually passed by the corresponding
// Desugarer, not a caller-reconstructed package with the same id.
// A known duplicate raises the actual source AssertionError. Technical
// inability to admit a structural key must never publish a partial map.
func (c *scopedPackageInvariantCollector) registerPkgInvariants(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl,pkg *ast.PPackage,invs []pkgInvariant) bool {
    if c==nil||s==nil||!owner.ScopedTypeInfoReadyFor(c.generation,nil){return false}
    actual,ok:=owner.ScopedDesugarOriginalPackageIn(s)
    if !ok||actual!=pkg||!admittedScopedPackageProduct(pkg){return false}
    present,known:=c.nonDupPkgInvs.Contains(pkg)
    if !known{return false}
    rt.Assert(!present,nil)
    present,known=c.dupPkgInvs.Contains(pkg)
    if !known{return false}
    rt.Assert(!present,nil)
    dups:=make([]in.Assertion,0)
    nonDups:=make([]in.Assertion,0)
    for _,inv:=range invs{
        if inv.duplicable{dups=append(dups,inv.assertion)}else{nonDups=append(nonDups,inv.assertion)}
    }
    dup,ok:=c.dupPkgInvs.Updated(pkg,dups)
    if !ok{return false}
    nonDup,ok:=c.nonDupPkgInvs.Updated(pkg,nonDups)
    if !ok{return false}
    c.dupPkgInvs=dup
    c.nonDupPkgInvs=nonDup
    return true
}

// Source constructs the direct package Set, filters the actual
// nonduplicable invariant Map in its factory's own predicate order, THEN
// flattens the resulting Map.values. HashMap.filterImpl may inline a
// remaining singleton child and change iteration order; do not project an
// accepted subset from the original iterator.
func (c *scopedPackageInvariantCollector) importedNonDupPkgInvariants(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl) ([]in.Assertion,bool) {
    if c==nil||s==nil||!owner.ScopedTypeInfoReadyFor(c.generation,nil){return nil,false}
    direct,ok:=owner.ScopedDesugarDirectPackageRootsIn(s)
    if !ok{return nil,false}
    builder,ok:=scalachamp.NewBuilder(c.roots,scalachamp.SetFactory)
    if !ok{return nil,false}
    // Even a singleton/empty collection never infers admission from the
    // absence of an equality/hash callback.
    for _,pkg:=range direct{
        if !admittedScopedPackageProduct(pkg)||!builder.Add(pkg){return nil,false}
    }
    imported:=builder.Result()
    filtered,ok:=c.nonDupPkgInvs.Filter(func(entry scalachamp.MapEntry[*ast.PPackage,[]in.Assertion])(bool,bool){
        return imported.Contains(entry.Key)
    },false)
    if !ok{return nil,false}
    out:=make([]in.Assertion,0)
    if !filtered.Each(func(entry scalachamp.MapEntry[*ast.PPackage,[]in.Assertion])bool{
        out=append(out,entry.Value...)
        return true
    }){return nil,false}
    return out,true
}
