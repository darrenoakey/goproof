// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual parsed Label fields and Translator.scala262–263 source List
// invariant result; Statement.scala185–189 original check.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
type sourcePLabelOwner struct{self *PLabel;invs *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]}
func newSourcePLabel(k *PReserved,id *PIdnDef,invs *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]],pos Pos)*PLabel{
 x:=NewPLabel(k,id,invs,pos);x.sourceLabel=&sourcePLabelOwner{x,invs}
 if _,known:=sourcePLabelFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLabel constructor"})};return x
}
func sourcePLabelFields(x *PLabel)(*sourcePLabelOwner,bool){
 if x==nil||x.Self()!=x||x.sourceLabel==nil{return nil,false}
 o:=x.sourceLabel;if o.self!=x||!sourcePDelimitedRef(x.invs,o.invs){return nil,false};_,known:=sourcePDelimitedFields(o.invs);return o,known
}
type sourceParsedLabelOwner struct{self *Label;name string;invs sourcewriterlist.List[Exp];check sourcewriterlist.List[*ConsistencyError]}
func sourceParsedLabelMarked(x *Label)bool{return x!=nil&&x.sourceParsedLabel!=nil}
func newSourceParsedLabel(name string,invs sourcewriterlist.List[Exp],pos Position,info Info,errT ErrorTrafo)(*Label,bool){
 if !invs.Known()||!sourcewriterlist.Forall(invs,sourcePureFunctionNodeOwnedExp){return nil,false}
 x:=NewLabel(name,invs.Values(),pos,info,errT);x.sourceParsedLabel=&sourceParsedLabelOwner{self:x,name:name,invs:invs}
 _,known:=sourceParsedLabelFields(x);return x,known
}
func sourceParsedLabelFields(x *Label)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !sourceParsedLabelMarked(x)||x.Self()!=x||x.sourceControlLabel!=nil||x.sourceMethodReturnLabel!=nil||x.sourceMethodReturnInvs!=nil{return no,false}
 o:=x.sourceParsedLabel
 if o.self!=x||o.name!=x.name||!sourceProgramListMatches(o.invs,x.invs)||!sourcewriterlist.Forall(o.invs,sourcePureFunctionNodeOwnedExp){return no,false}
 return o.invs,true
}
func sourceParsedLabelNodes(x *Label)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node];v,known:=sourceParsedLabelFields(x);if !known{return no,false}
 return sourcewriterlist.CovariantView[Exp,Node](v)
}
func sourceParsedLabelCheck(x *Label)[]*ConsistencyError{
 invs,known:=sourceParsedLabelFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label Check owner"})}
 o:=x.sourceParsedLabel
 native,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    first:=sourcewriterlist.Nil[*ConsistencyError]()
    if !Consistency.NoResult(x){first=sourcewriterlist.Literal(NewConsistencyError("Result variables are only allowed in postconditions of functions.",x.Pos()))}
    rest,known:=sourcewriterlist.FlatMapSeq(invs,func(v Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
        var no sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
        if v.IsSubtype(Bool){return sourcewriterlist.Nil[*ConsistencyError](),no,true}
        return sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("Label invariants must be of type Bool, but found %s",rt.Str(v.Typ())),v.Pos())),no,true
    })
    if !known{return nil,false};o.check=sourcewriterlist.Concat(first,rest);return o.check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label Check"})};return native
}
func sourceParsedLabelWithMeta(x *Label,second []any)(*Label,bool){
 invs,known:=sourceParsedLabelFields(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.invs,invs){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return newSourceParsedLabel(x.name,invs,pos,info,trafo)
}
