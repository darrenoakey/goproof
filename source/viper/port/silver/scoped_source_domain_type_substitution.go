// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala178–181,190–198 actual selected singleton substitution.
// Opaque source Map1 handle from actual literal or DomainType field;
// arbitrary native Map values cannot satisfy this source boundary.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
)
type ScopedSourceDomainTypeMap1 struct{owner *sourceDomainTypeMap1}
func NewScopedSourceDomainTypeMap1(k *TypeVar,v Type)(ScopedSourceDomainTypeMap1,bool){
    m,known:=sourceDomainTypeMap1Build(&sourceDomainTypeBinding{k,v})
    return ScopedSourceDomainTypeMap1{owner:m},known
}
func ScopedSourceDomainTypePartialMap(x *DomainType)(ScopedSourceDomainTypeMap1,bool){
    if !scopedSourceDomainTypeKnown(x){return ScopedSourceDomainTypeMap1{},false}
    return ScopedSourceDomainTypeMap1{owner:x.sourceDomainType.partial},true
}
func ScopedSourceDomainTypeFullMap(x *DomainType)(ScopedSourceDomainTypeMap1,bool){
    if !scopedSourceDomainTypeKnown(x){return ScopedSourceDomainTypeMap1{},false}
    return ScopedSourceDomainTypeMap1{owner:x.sourceDomainType.full},true
}
func(m ScopedSourceDomainTypeMap1)known()bool{return sourceDomainTypeMap1Known(m.owner)}
// Actual DomainType.make assert order is distinct from check:
// full Map.keys.toSet (fresh ImmutableKeySet retained), then independent
// typeParameters.toSet, then left keyset subsetOf right Set1.
func sourceDomainTypeMakeKeys(x *DomainType)bool{
    o:=x.sourceDomainType
    left:=&sourceDomainTypeKeySet{mapOwner:o.full}
    ops,known:=sourceDomainTypeKeyOps();if !known{return false}
    builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return false}
    o.params.Each(func(v *TypeVar){if known{known=builder.Add(v)}})
    if !known{return false}
    right:=builder.Result()
    if left.mapOwner.value.Len()!=right.Len(){return false}
    // Actual immutable keyset iterator yields the original stored key.
    equal,known:=right.Contains(left.mapOwner.pair.key)
    return known&&equal
}
func sourceDomainTypeSubstitute(typ Type,m ScopedSourceDomainTypeMap1)(Type,bool){
    return sourceScopedTypeSubstitute(typ,sourceTypeSubstitution{map1:m})
}
