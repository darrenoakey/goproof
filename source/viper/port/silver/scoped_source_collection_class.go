// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.CollectionClass Enumeration Seq,Set,Multiset.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/rt")
type sourceCollectionClassWitness struct{
    self *sourceCollectionClassWitness
    Module func()(first,known bool)
    EnumerationClass,ValClass func()bool
}
type sourceCollectionClassValue struct{outer *sourceCollectionClassOwner;id int32;name *string;raw *rt.EnumValue}
type sourceCollectionClassOwner struct{
    self *sourceCollectionClassOwner;witness *sourceCollectionClassWitness
    vmap *scalachamp.SourceMutableLookupMap[int32,*sourceCollectionClassValue]
    vset any;vsetDefined bool
    nmap *scalachamp.SourceMutableLookupMap[int32,string]
    nextId int32;nextName any;topId,bottomId int32
    values [3]*sourceCollectionClassValue
}
func sourceCollectionClassKnown(o *sourceCollectionClassOwner)bool{
    if o==nil||o.self!=o||o.witness==nil||o.witness.self!=o.witness||CollectionClassObj.sourceClass!=o||o.vmap==nil||o.nmap==nil||o.nextId!=3||o.topId!=3||o.bottomId!=0||o.vsetDefined||o.vset!=nil||o.nextName!=nil{return false}
    raw:=[3]*rt.EnumValue{CollectionClassObj.seq,CollectionClassObj.set,CollectionClassObj.multiset}
    for i,v:=range o.values{if v==nil||v.outer!=o||v.id!=int32(i)||v.name!=nil||v.raw==nil||v.raw!=raw[i]{return false}}
    return true
}
func sourceCollectionClassModule(w *sourceCollectionClassWitness)(*sourceCollectionClassOwner,bool){
    if w==nil||w.self!=w||w.Module==nil||w.EnumerationClass==nil||w.ValClass==nil{return nil,false}
    first,k:=w.Module();if !k||CollectionClassObj.sourceClassNativeAccessed{return nil,false}
    prior:=CollectionClassObj.sourceClass
    if !first{return prior,sourceCollectionClassKnown(prior)&&prior.witness==w}
    if prior!=nil||!w.EnumerationClass(){return nil,false}
    keys,k:=scalachamp.NewOps(func(v int32)(uint32,bool){return uint32(v),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
    o:=&sourceCollectionClassOwner{witness:w};o.self=o
    o.vmap,k=scalachamp.NewSourceMutableLookupMap[int32,*sourceCollectionClassValue](keys);if !k{return nil,false}
    o.vset=nil;o.vsetDefined=false
    o.nmap,k=scalachamp.NewSourceMutableLookupMap[int32,string](keys);if !k{return nil,false}
    o.nextId=0;o.nextName=nil;o.topId=0;o.bottomId=0
    raw:=[3]*rt.EnumValue{CollectionClassObj.seq,CollectionClassObj.set,CollectionClassObj.multiset}
    // Original noarg Value -> nextId then nextNameOrNull -> actual Val,
    // independent vmap absence/update and original id bounds.
    for i:=0;i<3;i++{
        id:=o.nextId;var name *string
        if !w.ValClass(){return nil,false}
        value:=&sourceCollectionClassValue{outer:o,id:id,name:name,raw:raw[i]}
        already,k:=o.vmap.Contains(id);if !k||already||!o.vmap.AddOne(id,value){return nil,false}
        o.vsetDefined=false;o.nextId=id+1;if o.nextId>o.topId{o.topId=o.nextId};if id<o.bottomId{o.bottomId=id};o.values[i]=value
    }
    CollectionClassObj.sourceClass=o;return o,sourceCollectionClassKnown(o)
}
func sourceCollectionClassGetCC(o *sourceCollectionClassOwner,t CollectionType)(*sourceCollectionClassValue,bool){
    if !sourceCollectionClassKnown(o)||!sourceSilverCollectionKnown(t){return nil,false}
    switch t.(type){case *SetType:return o.values[1],true;case *MultisetType:return o.values[2],true;case *SeqType:return o.values[0],true;default:return nil,false}
}
func sourceCollectionClassName(o *sourceCollectionClassOwner,v *sourceCollectionClassValue)(string,bool){
    if !sourceCollectionClassKnown(o)||v==nil||v.outer!=o{return "",false}
    // Stable Value case patterns in original Set,Multiset,Seq order.
    switch v{case o.values[1]:return "Set",true;case o.values[2]:return "Multiset",true;case o.values[0]:return "Seq",true;default:return "",false}
}
func sourceCollectionClassMakeCT(o *sourceCollectionClassOwner,v *sourceCollectionClassValue,t Type)(CollectionType,bool){
    if !sourceCollectionClassKnown(o)||v==nil||v.outer!=o{return nil,false}
    switch v{case o.values[1]:return sourceNewSilverCollectionType("SetType",t);case o.values[0]:return sourceNewSilverCollectionType("SeqType",t);case o.values[2]:return sourceNewSilverCollectionType("MultisetType",t);default:return nil,false}
}
func(x *CollectionClassObjT)requireOrdinaryCollectionClass(){
    if x.sourceClass!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source CollectionClass native entry held"})};x.sourceClassNativeAccessed=true
}
func(x *CollectionClassObjT)NewValue(name string)*rt.EnumValue{x.requireOrdinaryCollectionClass();return x.Enumeration.NewValue(name)}
func(x *CollectionClassObjT)NewValueId(id int,name string)*rt.EnumValue{x.requireOrdinaryCollectionClass();return x.Enumeration.NewValueId(id,name)}
func(x *CollectionClassObjT)Values()[]*rt.EnumValue{x.requireOrdinaryCollectionClass();return x.Enumeration.Values()}
func(x *CollectionClassObjT)WithName(name string)*rt.EnumValue{x.requireOrdinaryCollectionClass();return x.Enumeration.WithName(name)}
