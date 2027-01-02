// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Type.scala178–181 List-parameter DomainType.make.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceListDomainTypeMakeKeys(x *DomainType)bool{
    o:=x.sourceListDomainType
    // Original keys.toSet first then actual params.toSet.
    left:=&sourceDomainTypeMapNKeySet{owner:o.full.owner}
    right,k:=sourceListDomainTypeMakeSet(o);if !k||left.owner.source.Len()!=right.Len(){return false}
    if right.Len()==0{return true}
    same,known:=true,true
    completed:=left.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{same,known=right.Contains(e.Key);return same&&known})
    return completed&&same&&known
}
func sourceListDomainTypeSubstitute(x *DomainType,s sourceTypeSubstitution)(Type,bool){
    if !scopedSourceListDomainTypeKnown(x)||!s.known()||!sourceListDomainTypeMakeKeys(x){return nil,false}
    o:=x.sourceListDomainType
    // Original Map.map factory builder; actual fresh input tuple and
    // recursive substitute before fresh output binding/add.
    builder,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,o.full.owner.source.Factory());if !k{return nil,false}
    if !o.full.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        p:=NewScopedSourceTypeBinding(e.Key,e.Value)
        v,k:=sourceScopedTypeSubstitute(p.value,s);if !k{return false}
        next:=NewScopedSourceTypeBinding(p.key,v)
        return next.known()&&builder.Add(next.key,next.value)
    }){return nil,false}
    m,k:=sourceDomainTypeMapNResult(builder.Result());if !k{return nil,false}
    return sourceNewListDomainType(x.domainName,m,o.params)
}
