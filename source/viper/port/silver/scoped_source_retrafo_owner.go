// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Ast.scala288–292 ReTrafo primary PF and eager List fields.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceReasonPF struct{self *sourceReasonPF;isDefinedAt func(ErrorReason)(bool,bool);apply func(ErrorReason)(ErrorReason,bool)}
func newSourceReasonPF(defined func(ErrorReason)(bool,bool),apply func(ErrorReason)(ErrorReason,bool))(*sourceReasonPF,bool){
 if defined==nil||apply==nil{return nil,false}
 x:=&sourceReasonPF{isDefinedAt:defined,apply:apply};x.self=x;return x,true
}
func sourceReasonPFKnown(r *sourceReasonPF)bool{return r!=nil&&r.self==r&&r.isDefinedAt!=nil&&r.apply!=nil}
type sourceReTrafoOwner struct{
 self *ReTrafo;reason *sourceReasonPF
 eTransformations sourcewriterlist.List[*sourceErrorPF]
 rTransformations sourcewriterlist.List[*sourceReasonPF]
 nTransformations sourceoption.Option[ErrorNode]
}
func sourceNewReTrafo(reason *sourceReasonPF)(*ReTrafo,bool){
 if !sourceReasonPFKnown(reason){return nil,false}
 x:=&ReTrafo{reason:func(ErrorReason)(ErrorReason,bool){panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source ReTrafo PF projection"})}}
 errors:=sourcewriterlist.Nil[*sourceErrorPF]()
 reasons:=sourcewriterlist.Literal(reason)
 node:=sourceoption.None[ErrorNode]()
 x.sourceOwner=&sourceReTrafoOwner{x,reason,errors,reasons,node}
 return x,true
}
func sourceReTrafoFields(x *ReTrafo)(*sourceReTrafoOwner,bool){
 if x==nil||x.sourceOwner==nil{return nil,false};o:=x.sourceOwner
 if o.self!=x||!sourceReasonPFKnown(o.reason)||!o.eTransformations.Known()||!o.eTransformations.IsEmpty()||!o.rTransformations.Known()||o.rTransformations.Len()!=1||sourcewriterlist.Head(o.rTransformations)!=o.reason||!o.nTransformations.Known()||!o.nTransformations.IsEmpty(){return nil,false}
 return o,true
}
