// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original PredicateInstanceASTExtension.scala20–43 and
// PredicateInstancePASTExtension.scala45–47 actual source List owner.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourcePredicateInstanceOwner struct{
 self *PredicateInstance
 name string
 args sourcewriterlist.List[Exp]
 check sourcewriterlist.List[*ConsistencyError]
}
func sourceNewPredicateInstance(name string,args sourcewriterlist.List[Exp],pos Position,info Info,errT ErrorTrafo)(*PredicateInstance,bool){
 if !args.Known()||!sourcewriterlist.Forall(args,sourcePureFunctionNodeOwned){return nil,false}
 x:=NewPredicateInstance(name,args.Values(),pos,info,errT)
 x.sourceInstance=&sourcePredicateInstanceOwner{self:x,name:name,args:args}
 _,known:=sourcePredicateInstanceFields(x);return x,known
}
func sourcePredicateInstanceFields(x *PredicateInstance)(*sourcePredicateInstanceOwner,bool){
 if x==nil||!sourcePureFunctionNodeOwned(x)||x.sourceInstance==nil{return nil,false}
 o:=x.sourceInstance
 return o,o.self==x&&o.name==x.p&&sourceProgramListMatches(o.args,x.args)
}
func sourcePredicateInstanceType()(*DomainType,bool){
 // Actual def getType: fresh DomainType each demand, original companion
 // name then canonical Map0 and Nil params, not a cached native type.
 name:=PredicateInstanceObj.PredicateInstanceDomainName()
 partial:=ScopedSourceDomainEmptyTypeMap()
 params:=sourcewriterlist.Nil[*TypeVar]()
 return NewScopedSourceEmptyDomainType(name,partial,params)
}
func sourcePredicateInstanceNodes(x *PredicateInstance)(sourcewriterlist.List[Node],bool){
 o,known:=sourcePredicateInstanceFields(x);if !known{return sourcewriterlist.List[Node]{},false}
 return sourcewriterlist.CovariantView[Exp,Node](o.args)
}
func sourcePredicateInstanceCheck(x *PredicateInstance)[]*ConsistencyError{
 o,known:=sourcePredicateInstanceFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance Check owner"})}
 v,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
  output,known:=sourcewriterlist.FlatMapSeq(o.args,func(e Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
   checked,known:=sourceCheckPureList(e);return checked,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},known
  });if !known{return nil,false}
  o.check=output;return output.Values(),true
 },func(raw []*ConsistencyError)bool{return sourceProgramListMatches(o.check,raw)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance Check"})}
 return v
}
func sourceTranslatePPredicateInstance(t *Translator,x *PPredicateInstance)(Exp,bool){
 o,known:=sourcePPredicateInstanceFields(x);if !known{return nil,false}
 name:=o.id.Name()
 args,known:=sourcePDelimitedToSeq(o.args.Inner());if !known{return nil,false}
 translated,known:=sourcewriterlist.MapQualified(args,func(e PExp)(Exp,bool){v:=t.Exp(e);return v,sourcePureFunctionNodeOwned(v)});if !known{return nil,false}
 pos,known:=sourceLiftTranslatorPosition(x);if !known{return nil,false}
 return sourceNewPredicateInstance(name,translated,pos,NoInfo,NoTrafos)
}
