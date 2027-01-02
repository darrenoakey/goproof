// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala152–188 actual nullary library DomainType, canonical
// empty immutable Map0 and parameter Seq.empty concrete List Nil.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type scopedSourceEmptyDomainTypeOwner struct{
 self *DomainType
 name string
 partial,full ScopedSourceDomainTypeMap0
 params sourcewriterlist.List[*TypeVar]
 check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceEmptyDomainTypeMarked(x *DomainType)bool{return x!=nil&&x.sourceEmptyDomainType!=nil}
func NewScopedSourceEmptyDomainType(name string,partial ScopedSourceDomainTypeMap0,params sourcewriterlist.List[*TypeVar])(*DomainType,bool){
 if !partial.known()||!params.Known()||!params.IsEmpty(){return nil,false}
 // Actual List.map empty, no tuple/get callback; Map.from(Nil)
 // returns canonical Map0. Same params Nil retained.
 mapped:=sourcewriterlist.Map(params,func(*TypeVar)*ScopedSourceTypeBinding{panic(SourceAnnotationInfoUnavailable{Stage:"empty source DomainType parameter callback"})})
 if !mapped.IsEmpty(){return nil,false}
 full:=ScopedSourceDomainEmptyTypeMap()
 x:=&DomainType{domainName:name,partialTypVarsMap:partial.native,typeParameters:params.Values(),typVarsMap:full.native}
 x.InitSelf(x)
 x.sourceEmptyDomainType=&scopedSourceEmptyDomainTypeOwner{self:x,name:name,partial:partial,full:full,params:params}
 return x,scopedSourceEmptyDomainTypeKnown(x)
}
func scopedSourceEmptyDomainTypeKnown(x *DomainType)bool{
 if !ScopedSourceEmptyDomainTypeMarked(x)||x.Self()!=x||x.sourceDomainType!=nil||x.sourceVectorDomainType!=nil||x.sourceListDomainType!=nil{return false}
 o:=x.sourceEmptyDomainType
 return o.self==x&&o.name==x.domainName&&o.partial.known()&&o.full.known()&&o.params.Known()&&o.params.IsEmpty()&&
   o.partial.native==x.partialTypVarsMap&&o.full.native==x.typVarsMap&&len(x.typeParameters)==0
}
func sourceEmptyDomainTypeEqual(a,b *DomainType)(bool,bool){
 if !scopedSourceEmptyDomainTypeKnown(a)||!scopedSourceEmptyDomainTypeKnown(b){return false,false}
 if a==b{return true,true}
 same,known:=SourceCauseStringEqual(a.domainName,b.domainName);if !known||!same{return same,known}
 return a.sourceEmptyDomainType.partial.source==b.sourceEmptyDomainType.partial.source,true
}
func sourceEmptyDomainTypeHash(x *DomainType)(uint32,bool){
 if !scopedSourceEmptyDomainTypeKnown(x){return 0,false}
 name,known:=scalavalue.ScalaUTF16StringHash(x.domainName);if !known{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("DomainType",name,scalavalue.ScalaMapValueHash(nil))
}
func sourceEmptyDomainTypeSubtype(a,b *DomainType)(bool,bool){
 if !scopedSourceEmptyDomainTypeKnown(a)||!scopedSourceEmptyDomainTypeKnown(b){return false,false}
 // Original first name guard, then full empty map forall, no
 // binding tuple/get or recursive subtype demand.
 return SourceCauseStringEqual(a.domainName,b.domainName)
}
type sourceEmptyDomainKeyView struct{map0 ScopedSourceDomainTypeMap0}
type sourceEmptyDomainValueView struct{map0 ScopedSourceDomainTypeMap0}
func sourceEmptyDomainSet()(scalachamp.Set[*TypeVar],bool){
 keys,known:=sourceDomainTypeKeyOps();if !known{return scalachamp.Set[*TypeVar]{},false}
 return scalachamp.Empty(keys,scalachamp.SetFactory)
}
func sourceEmptyDomainTypeCheck(x *DomainType)[]*ConsistencyError{
 if !scopedSourceEmptyDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType check owner"})}
 o:=x.sourceEmptyDomainType
 actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    // Original params.toSet, separate full Map.keys view then toSet.
    left,known:=sourceEmptyDomainSet();if !known{return nil,false}
    view:=&sourceEmptyDomainKeyView{map0:o.full}
    if !view.map0.known(){return nil,false}
    right,known:=sourceEmptyDomainSet();if !known||left.Len()!=0||right.Len()!=0{return nil,false}
    o.check=sourcewriterlist.Nil[*ConsistencyError]()
    return o.check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType check"})};return actual
}
func sourceEmptyDomainTypeArguments(x *DomainType)sourcewriterlist.List[Type]{
 if !scopedSourceEmptyDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType arguments"})}
 return sourcewriterlist.Map(x.sourceEmptyDomainType.params,func(*TypeVar)Type{panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType argument lookup"})})
}
func sourceEmptyDomainTypeIsConcrete(x *DomainType)bool{
 if !scopedSourceEmptyDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType isConcrete"})}
 values:=&sourceEmptyDomainValueView{map0:x.sourceEmptyDomainType.full}
 return values.map0.known() // actual values.forall has no callback
}
func sourceEmptyDomainTypeSubstitute(x *DomainType,s sourceTypeSubstitution)(Type,bool){
 if !scopedSourceEmptyDomainTypeKnown(x)||!s.known(){return nil,false}
 o:=x.sourceEmptyDomainType
 // Original make assertion full Map.keys.toSet THEN params.toSet.
 view:=&sourceEmptyDomainKeyView{map0:o.full}
 if !view.map0.known(){return nil,false}
 left,known:=sourceEmptyDomainSet();if !known{return nil,false}
 right,known:=sourceEmptyDomainSet();if !known||left.Len()!=0||right.Len()!=0{return nil,false}
 // Actual Map0.map factory empty -> Map0, no tuple callbacks.
 return NewScopedSourceEmptyDomainType(o.name,ScopedSourceDomainEmptyTypeMap(),o.params)
}

// Actual same-node ContextVisitor on the nullary DomainType primary
// name and Map0 (no map entry callbacks), no type-parameter children.
func sourcePermissionEmptyDomainTypeSame(x *DomainType)bool{
 if !scopedSourceEmptyDomainTypeKnown(x){return false}
 o:=x.sourceEmptyDomainType
 children:=x.Children();if len(children)!=2{return false}
 name,ok:=children[0].(string);if !ok||name!=o.name||!sourcePermissionMap1Slot(children[1],x.partialTypVarsMap){return false}
 mapped:=ScopedSourceDomainEmptyTypeMap() // original Map0.map
 c:=x.Children();if len(c)!=2{return false}
 current,ok:=c[0].(string);if !ok{return false}
 same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
 return sourcePermissionMap1Slot(c[1],x.partialTypVarsMap)&&mapped.known()&&o.partial.source==mapped.source
}
