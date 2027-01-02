// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// BaseVerifier.scala69–99 and StateConsolidator.scala65–71/149–151.
// Selected actual Default mode Lazy, constructor and early identity
// branches only. Reachable consolidation body separately translated.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption")
type sourceDefaultConsolidatorOwner struct{self *DefaultStateConsolidator;base *sourceBaseVerifierOwner;w *sourceDefaultConsolidatorWitness}
type sourceDefaultConsolidatorWitness struct{
 self *sourceDefaultConsolidatorWitness
 verifier Verifier
 annotationModule func()bool
 annotation func(silver.Member,silver.Reporter)(sourceoption.Option[*rt.EnumValue],bool)
 configMode func(*Config)(*rt.EnumValue,bool)
 modeKnown func(*rt.EnumValue)bool
 mask func(*Config)(bool,bool)
 minimalMode,defaultMode func()(*rt.EnumValue,bool)
 equalMode func(*rt.EnumValue,*rt.EnumValue)(bool,bool)
 class func()bool
 config func()(*Config,bool)
 analyze func(*Config)(bool,bool)
}
func sourceConsolidatorBase(v Verifier,s *State)(*sourceBaseVerifierOwner,bool){
 switch actual:=v.(type){
 case *WorkerVerifierImpl:if actual!=nil&&sourceWorkerVerifierKnown(&actual.WorkerVerifierBase)&&sourceMethodExecutionStateKnown(s){return actual.sourceBase,true}
 case *DefaultMainVerifierImpl:if actual!=nil&&sourceMainVerifierKnown(&actual.DefaultMainVerifierBase)&&sourceSpecificationStateKnown(s){return actual.sourceBase,true}
 }
 return nil,false
}
func(w *sourceDefaultConsolidatorWitness)known(v Verifier)bool{return w!=nil&&w.self==w&&w.verifier==v&&w.annotationModule!=nil&&w.annotation!=nil&&w.configMode!=nil&&w.modeKnown!=nil&&w.mask!=nil&&w.minimalMode!=nil&&w.defaultMode!=nil&&w.equalMode!=nil&&w.class!=nil&&w.config!=nil&&w.analyze!=nil}
func sourceDefaultConsolidatorKnown(x *DefaultStateConsolidator)bool{
 if x==nil||x.Self()!=x||x.sourceDefault==nil{return false};o:=x.sourceDefault
 return o.self==x&&o.base!=nil&&o.base.defaultConsolidator==o&&sourceBaseVerifierKnown(o.base.base)&&o.w.known(o.base.self)&&x.config==o.base.config
}
func(x *DefaultStateConsolidator)requireOrdinaryDefaultConsolidator(){if x.sourceDefault!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Default consolidation native operation held"})}}
func sourceBaseDefaultConsolidator(v Verifier,s *State,w *sourceDefaultConsolidatorWitness)(*DefaultStateConsolidator,bool){
 base,k:=sourceConsolidatorBase(v,s);if !k||!w.known(v){return nil,false}
 // Original currentMember match, actual AnnotationSupporter receiver
 // and reporter when Some, independently fallback config option.
 member:=s.sourceInitialState.args.member;if !member.Known(){return nil,false}
 var mode *rt.EnumValue
 if member.IsDefined(){
  if !w.annotationModule(){return nil,false};opt,k:=w.annotation(member.Get(),v.Reporter());if !k||!opt.Known(){return nil,false}
  if opt.IsDefined(){mode=opt.Get()}else{mode,k=w.configMode(base.config);if !k{return nil,false}}
 }else{mode,k=w.configMode(base.config);if !k{return nil,false}}
 if mode==nil||!w.modeKnown(mode){return nil,false}
 // Original mask guard before independent stable Minimal then Default.
 mask,k:=w.mask(base.config);if !k||mask{return nil,false}
 minimal,k:=w.minimalMode();if !k||minimal==nil||!w.modeKnown(minimal){return nil,false};same,k:=w.equalMode(minimal,mode);if !k||same{return nil,false}
 selected,k:=w.defaultMode();if !k||selected==nil||!w.modeKnown(selected){return nil,false}
 same,k=w.equalMode(selected,mode);if !k||!same{return nil,false}
 raw,k:=base.base.defaultStateConsolidator_.GetQualified(func()(StateConsolidationRules,bool){
  // Original actual class before protected config val constructor;
  // inherited SymbolicExecutionRules debugOn Lazy stays untouched.
  if base.defaultConsolidator!=nil||!w.class(){return nil,false}
  x:=&DefaultStateConsolidator{config:base.config};x.InitSelf(x)
  o:=&sourceDefaultConsolidatorOwner{self:x,base:base,w:w};x.sourceDefault=o;base.defaultConsolidator=o
  return x,sourceDefaultConsolidatorKnown(x)
 },func(r StateConsolidationRules)bool{x,k:=r.(*DefaultStateConsolidator);return k&&sourceDefaultConsolidatorKnown(x)&&x.sourceDefault.w==w})
 if !k{return nil,false};x,k:=raw.(*DefaultStateConsolidator);return x,k&&sourceDefaultConsolidatorKnown(x)
}
func sourceDefaultConsolidatorInfeasible(x *DefaultStateConsolidator,s *State,v Verifier)(bool,bool){
 base,k:=sourceConsolidatorBase(v,s);if !k||!sourceDefaultConsolidatorKnown(x)||x.sourceDefault.base!=base{return false,false}
 // Original v.decider receiver before isPathMarkedInfeasible:
 // actual global Config and analyzeInfeasiblePaths && PCS.
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider||!sourceDefaultDeciderKnown(d){return false,false}
 w:=x.sourceDefault.w
 cfg,k:=w.config();if !k||cfg!=base.config{return false,false}
 enabled,k:=w.analyze(cfg);if !k||!enabled{return false,k}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false,false};return sourcePathStackMarkedInfeasible(p)
}
func sourceDefaultConsolidateEarly(x *DefaultStateConsolidator,s *State,v Verifier)(*State,bool){
 marked,k:=sourceDefaultConsolidatorInfeasible(x,s,v)
 if !k||!marked{return nil,false} // original reachable body held
 return s,true
}
func sourceDefaultConsolidateOptionallyEarly(x *DefaultStateConsolidator,s *State,v Verifier)(*State,bool){
 base,k:=sourceConsolidatorBase(v,s);if !k||!sourceDefaultConsolidatorKnown(x)||x.sourceDefault.base!=base{return nil,false}
 if !s.sourceInitialState.retrying{return s,true}
 return sourceDefaultConsolidateEarly(x,s,v)
}
