// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Ast.scala282–286 ErrTrafo first-list PF and three eager vals.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceErrorPF struct{
 self *sourceErrorPF
 isDefinedAt func(AbstractVerificationError)(bool,bool)
 apply func(AbstractVerificationError)(AbstractVerificationError,bool)
}
func newSourceErrorPF(isDefinedAt func(AbstractVerificationError)(bool,bool),apply func(AbstractVerificationError)(AbstractVerificationError,bool))(*sourceErrorPF,bool){
 if isDefinedAt==nil||apply==nil{return nil,false}
 x:=&sourceErrorPF{isDefinedAt:isDefinedAt,apply:apply};x.self=x;return x,true
}
func sourceErrorPFKnown(x *sourceErrorPF)bool{return x!=nil&&x.self==x&&x.isDefinedAt!=nil&&x.apply!=nil}
type sourceErrTrafoOwner struct{
 self *ErrTrafo
 error *sourceErrorPF
 eTransformations sourcewriterlist.List[*sourceErrorPF]
 rTransformations sourcewriterlist.List[*sourceReasonPF]
 nTransformations sourceoption.Option[ErrorNode]
}
func sourceNewErrTrafo(error *sourceErrorPF)(*ErrTrafo,bool){
 if !sourceErrorPFKnown(error){return nil,false}
 // The existing combined native PF API is not the original partial
 // function object. Retained source consumers must independently
 // demand isDefinedAt and apply; native dispatch remains technical.
 x:=&ErrTrafo{error_:func(AbstractVerificationError)(AbstractVerificationError,bool){panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source ErrTrafo partial function"})}}
 eTransformations:=sourcewriterlist.Literal(error)
 rTransformations:=sourcewriterlist.Nil[*sourceReasonPF]()
 nTransformations:=sourceoption.None[ErrorNode]()
 x.sourceOwner=&sourceErrTrafoOwner{x,error,eTransformations,rTransformations,nTransformations}
 return x,true
}
func sourceErrTrafoFields(x *ErrTrafo)(*sourceErrTrafoOwner,bool){
 if x==nil||x.sourceOwner==nil{return nil,false};o:=x.sourceOwner
 if o.self!=x||!sourceErrorPFKnown(o.error)||!o.eTransformations.Known()||o.eTransformations.Len()!=1||sourcewriterlist.Head(o.eTransformations)!=o.error||!o.rTransformations.Known()||!o.rTransformations.IsEmpty()||!o.nTransformations.Known()||!o.nTransformations.IsEmpty(){return nil,false}
 return o,true
}
