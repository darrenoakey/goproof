// Original Main.createInitialState selected actual annotations/defaults.
// Selected source path; unbound physical and positive wildcard/warning cases held.
package silicon
import ("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp")
type sourceMainInitialStateEffects struct{
 self *sourceMainInitialStateEffects
 main *DefaultMainVerifierImpl
 resources *sourceInitialResourceWitness
 annotations *sourceInitialAnnotationModesWitness
 defaults *sourceStateDefaultWitness
 verifierConfig func()(*Config,bool)
 exhaleMode func(*Config,bool)(ExhaleMode,bool)
 moreJoins func(*Config)(sourceoption.Option[*rt.EnumValue],bool)
 counterexampleSupplied func(*Config)(bool,bool)
 unsafeWildcardOptimization func(*Config)(bool,bool)
 permLocations *sourceBuiltinOrderedWitness[silver.Location]
 cacheModule,cacheEmptyVarargs func()bool
 cacheKeys *scalachamp.Ops[string]
 joinKnown func(*rt.EnumValue)bool
}
func (w *sourceMainInitialStateEffects)known(m *DefaultMainVerifierImpl,p *silver.Program)bool{
 return w!=nil&&w.self==w&&m!=nil&&w.main==m&&sourceMainVerifierKnown(&m.DefaultMainVerifierBase)&&w.resources.known(p)&&w.annotations.known()&&w.defaults.known()&&w.verifierConfig!=nil&&w.exhaleMode!=nil&&w.moreJoins!=nil&&w.counterexampleSupplied!=nil&&w.unsafeWildcardOptimization!=nil&&w.permLocations.known()&&w.cacheModule!=nil&&w.cacheEmptyVarargs!=nil&&w.cacheKeys!=nil&&w.joinKnown!=nil
}
func sourceMainInitialMode(m *DefaultMainVerifierImpl,member silver.Member,w *sourceMainInitialStateEffects,qp bool)(bool,bool){
 // Original AnnotationSupporter module receiver before member and reporter.
 a,k:=w.annotations.module();if !k||a!=AnnotationSupporter{return false,false}
 reporter:=m.Reporter();if !m.sourceMain.w.reporterKnown(reporter){return false,false}
 option,k:=sourceInitialAnnotationExhale(a,member,reporter,qp,w.annotations);if !k||!option.Known(){return false,false}
 if option.IsDefined(){
    actual:=option.Get()
    complete,k:=w.annotations.exhale(1);if !k||complete==nil{return false,false};if actual==complete{return true,true}
    greedy,k:=w.annotations.exhale(0);if !k||greedy==nil{return false,false}
    if actual!=greedy{ondemand,k:=w.annotations.exhale(2);if !k||ondemand==nil||actual!=ondemand{return false,false}}
    if !qp{
      config,k:=w.verifierConfig();if !k||config==nil{return false,false}
      supplied,k:=w.counterexampleSupplied(config);if !k||supplied{return false,false} // counterexample-warning source path held
    }
    return false,true
 }
 config,k:=w.verifierConfig();if !k||config==nil{return false,false}
 mode,k:=w.exhaleMode(config,qp);if !k||mode==nil{return false,false}
 complete,k:=w.annotations.exhale(1);return mode==complete,k&&complete!=nil
}
func sourceMainInitialJoin(m *DefaultMainVerifierImpl,member silver.Member,w *sourceMainInitialStateEffects)(*rt.EnumValue,bool){
 a,k:=w.annotations.module();if !k||a!=AnnotationSupporter{return nil,false}
 reporter:=m.Reporter();if !m.sourceMain.w.reporterKnown(reporter){return nil,false}
 annotated,k:=sourceInitialAnnotationJoin(a,member,reporter,w.annotations);if !k||!annotated.Known(){return nil,false}
 if _,method:=member.(*silver.Method);method{
   if annotated.IsDefined(){v:=annotated.Get();return v,w.joinKnown(v)}
   config,k:=w.verifierConfig();if !k||config==nil{return nil,false}
   actual,k:=w.moreJoins(config);if !k||!actual.Known(){return nil,false}
   if actual.IsDefined(){v:=actual.Get();return v,w.joinKnown(v)}
 }
 off,k:=w.annotations.join(0);return off,k&&w.joinKnown(off)
}
func sourceMainCreateInitialState(m *DefaultMainVerifierImpl,member silver.Member,p *silver.Program,data *sourceMainPreambleDataPair,w *sourceMainInitialStateEffects)(*State,bool){
 if !w.known(m,p)||data==nil||!data.functionData.Known()||!data.predicateData.Known(){return nil,false}
 resources,k:=sourceMainInitialResources(member,p,w.resources);if !k{return nil,false}
 mce,k:=sourceMainInitialMode(m,member,w,false);if !k{return nil,false}
 mceQP,k:=sourceMainInitialMode(m,member,w,true);if !k{return nil,false}
 joins,k:=sourceMainInitialJoin(m,member,w);if !k{return nil,false}
 // Original methodPermCache fresh mutable.HashMap even when unsafe optimization false.
 if !w.cacheModule()||!w.cacheEmptyVarargs(){return nil,false}
 cache,k:=scalachamp.NewSourceMutableLookupMap[string,*sourceBuiltinOrderedSet[silver.Location]](w.cacheKeys);if !k||cache==nil||cache.Size()!=0{return nil,false}
 config,k:=w.verifierConfig();if !k||config==nil{return nil,false}
 unsafe,k:=w.unsafeWildcardOptimization(config);if !k||unsafe{return nil,false}
 locations,k:=sourceBuiltinOrderedEmpty(w.permLocations);if !k{return nil,false}
 // Original State companion receiver before independent explicit named argument occurrences.
 token,k:=sourceStateApplyDemand(w.defaults);if !k{return nil,false}
 args:=sourceInitialStateArgs{program:p,currentBlock:sourceoption.None[any](),functionData:data.functionData,predicateData:data.predicateData,qpFields:resources.fields,qpPredicates:resources.predicates,qpWands:resources.wands,permLocations:locations}
 // Independent actual predSnapGenerator.snapMap and formalVarMap demands.
 snap:=m.PredSnapGenerator();owner,k:=sourcePredicateSnapFields(snap);if !k||snap!=m.sourceMain.snap{return nil,false};args.predicateSnapMap=owner.snapMap
 snap=m.PredSnapGenerator();owner,k=sourcePredicateSnapFields(snap);if !k||snap!=m.sourceMain.snap{return nil,false};args.predicateFormalMap=owner.formalVarMap
 args.member=sourceoption.Some(member);args.resourceTriggers=resources.triggers;args.mce=mce;args.mceQP=mceQP;args.moreJoins=joins
 return sourceStateApplyMember(token,args)
}

