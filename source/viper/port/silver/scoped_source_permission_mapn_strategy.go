// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected ContextVisitor map tuples on Tuple MapN retained
// source producer: original key then value, same-node visitor only.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
)
func sourcePermissionMapNRewrite(m ScopedSourceDomainTypeMapN,next func(Node)(Node,bool))(ScopedSourceDomainTypeMapN,bool){
 var no ScopedSourceDomainTypeMapN
 if !m.known()||next==nil{return no,false}
 builder,known:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,m.owner.source.Factory());if !known{return no,false}
 if !m.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
   p:=NewScopedSourceTypeBinding(e.Key,e.Value)
   n,known:=next(p.key);if !known{return false}
   key,ok:=n.(*TypeVar);if !ok||!sourceDomainTypeKeyKnown(key){return false}
   n,known=next(p.value);if !known{return false}
   v,ok:=n.(Type);if !ok||!sourcePureFunctionNodeOwned(v){return false}
   mapped:=NewScopedSourceTypeBinding(key,v)
   return mapped.known()&&builder.Add(mapped.key,mapped.value)
 }){return no,false}
 return sourceDomainTypeMapNResult(builder.Result())
}
func sourcePermissionMapNEqual(a,b ScopedSourceDomainTypeMapN)(bool,bool){
 return sourceDomainTypeMapNEqual(a,b,func(a,b Type)(bool,bool){return SourceCauseTypeEqual(a,b,make(map[SourceCauseTypePair]bool))})
}
func sourcePermissionVectorDomainTypeSame(x *DomainType,next func(Node)(Node,bool))bool{
 if !scopedSourceVectorDomainTypeKnown(x){return false}
 o:=x.sourceVectorDomainType
 c:=x.Children();if len(c)!=2{return false}
 name,ok:=c[0].(string);if !ok||name!=o.name||!sourcePermissionMap1Slot(c[1],x.partialTypVarsMap){return false}
 mapped,known:=sourcePermissionMapNRewrite(o.partial,next);if !known{return false}
 children:=x.Children();if len(children)!=2{return false}
 current,ok:=children[0].(string);if !ok{return false}
 same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
 if !sourcePermissionMap1Slot(children[1],x.partialTypVarsMap){return false}
 same,known=sourcePermissionMapNEqual(o.partial,mapped);return same&&known
}
func sourcePermissionListDomainTypeSame(x *DomainType,next func(Node)(Node,bool))bool{
 if !scopedSourceListDomainTypeKnown(x){return false}
 o:=x.sourceListDomainType
 c:=x.Children();if len(c)!=2{return false}
 name,ok:=c[0].(string);if !ok||name!=o.name||!sourcePermissionMap1Slot(c[1],x.partialTypVarsMap){return false}
 mapped,known:=sourcePermissionMapNRewrite(o.partial,next);if !known{return false}
 children:=x.Children();if len(children)!=2{return false}
 current,ok:=children[0].(string);if !ok{return false}
 same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
 if !sourcePermissionMap1Slot(children[1],x.partialTypVarsMap){return false}
 same,known=sourcePermissionMapNEqual(o.partial,mapped);return same&&known
}
func sourcePermissionDomainAppMapNSame(x *DomainFuncApp,next func(Node)(Node,bool),nextExp func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))bool{
 if !scopedSourceDomainAppMapNKnown(x){return false}
 o:=x.sourceDomainAppMapN
 children:=x.Children();if len(children)!=3{return false}
 name,ok:=children[0].(string);if !ok||name!=o.name||!sourceDomainMetadataSlot(children[1],x.args,o.args)||!sourcePermissionMap1Slot(children[2],x.typVarMap){return false}
 mapped,known:=sourceLibrarySeqMap(o.args,nextExp);if !known{return false}
 mappedTypes,known:=sourcePermissionMapNRewrite(o.types,next);if !known{return false}
 c:=x.Children();if len(c)!=3{return false}
 current,ok:=c[0].(string);if !ok{return false}
 same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
 if !sourceDomainMetadataSlot(c[1],x.args,o.args){return false}
 same,known=sourceDomainAppSeqEqual(o.args,mapped,equal);if !known||!same{return false}
 if !sourcePermissionMap1Slot(c[2],x.typVarMap){return false}
 same,known=sourcePermissionMapNEqual(o.types,mappedTypes);return same&&known
}
