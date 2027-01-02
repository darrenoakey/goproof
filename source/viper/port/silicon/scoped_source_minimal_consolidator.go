// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// BaseVerifier.scala69–99 original selected Minimal consolidation,
// StateConsolidator.scala47 constructor and identity consolidate.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption")
type sourceMinimalConsolidatorOwner struct{self *MinimalStateConsolidator;worker *WorkerVerifierImpl;w *sourceMinimalConsolidatorWitness}
type sourceMinimalConsolidatorWitness struct{
 self *sourceMinimalConsolidatorWitness;worker *WorkerVerifierImpl
 annotationModule func()bool
 annotation func(silver.Member,silver.Reporter)(sourceoption.Option[*rt.EnumValue],bool)
 configMode func(*Config)(*rt.EnumValue,bool)
 modeKnown func(*rt.EnumValue)bool
 mask func(*Config)(bool,bool)
 minimalMode func()(*rt.EnumValue,bool)
 equalMode func(*rt.EnumValue,*rt.EnumValue)(bool,bool)
 class func()bool
}
func(w *sourceMinimalConsolidatorWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.annotationModule!=nil&&w.annotation!=nil&&w.configMode!=nil&&w.modeKnown!=nil&&w.mask!=nil&&w.minimalMode!=nil&&w.equalMode!=nil&&w.class!=nil}
func sourceMinimalConsolidatorKnown(x *MinimalStateConsolidator)bool{
 if x==nil||x.Self()!=x||x.sourceMinimal==nil{return false};o:=x.sourceMinimal
 return o.self==x&&o.w.known(o.worker)&&o.worker.sourceBase.minimal==o
}
func(x *MinimalStateConsolidator)requireOrdinaryMinimalConsolidator(){if x.sourceMinimal!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Minimal consolidation native operation held"})}}
func sourceWorkerMinimalConsolidator(v *WorkerVerifierImpl,s *State,w *sourceMinimalConsolidatorWitness)(*MinimalStateConsolidator,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s){return nil,false}
 // Original currentMember Option, actual AnnotationSupporter receiver
 // and reporter argument, fallback actual retained config field.
 member:=s.sourceInitialState.args.member;if !member.Known()||member.IsEmpty()||!w.annotationModule(){return nil,false}
 value,k:=w.annotation(member.Get(),v.Reporter());if !k||!value.Known(){return nil,false}
 var mode *rt.EnumValue
 if value.IsDefined(){mode=value.Get()}else{mode,k=w.configMode(v.sourceBase.config);if !k{return nil,false}}
 if mode==nil||!w.modeKnown(mode){return nil,false}
 // Original mask guard before stable Minimal module and equality.
 masked,k:=w.mask(v.sourceBase.config);if !k||masked{return nil,false}
 minimal,k:=w.minimalMode();if !k||minimal==nil||!w.modeKnown(minimal){return nil,false}
 same,k:=w.equalMode(minimal,mode);if !k||!same{return nil,false}
 b:=&v.BaseVerifierBase
 o:=v.sourceBase
 result,k:=b.minimalStateConsolidator_.GetQualified(func()(StateConsolidationRules,bool){
  if o.minimal!=nil||!w.class(){return nil,false}
  x:=&MinimalStateConsolidator{};x.InitSelf(x)
  owner:=&sourceMinimalConsolidatorOwner{self:x,worker:v,w:w};x.sourceMinimal=owner;o.minimal=owner
  return x,sourceMinimalConsolidatorKnown(x)
 },func(r StateConsolidationRules)bool{x,k:=r.(*MinimalStateConsolidator);return k&&sourceMinimalConsolidatorKnown(x)&&x.sourceMinimal.w==w})
 if !k{return nil,false};x,k:=result.(*MinimalStateConsolidator);return x,k&&sourceMinimalConsolidatorKnown(x)
}
