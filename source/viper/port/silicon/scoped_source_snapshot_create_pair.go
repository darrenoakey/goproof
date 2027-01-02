// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// SnapshotSupporter.scala158–211 original selected successful
// DefaultSnapshotSupporter.createSnapshotPair with non-Unit source Snap.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceSnapshotCreatePairWitness struct{
 self *sourceSnapshotCreatePairWitness
 supporter *DefaultSnapshotSupporter
 projection *sourceSnapshotProjectionWitness
 combine *sourceSnapshotCombineWitness
 unit *sourceSnapshotUnitWitness
 equals *sourceEqualsEffects
 assume *sourceDeciderAssumeWitness
 optionModule,utilsModule func()bool
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
}
func(w *sourceSnapshotCreatePairWitness)known(x *DefaultSnapshotSupporter)bool{
 return w!=nil&&w.self==w&&w.supporter==x&&x!=nil&&x.sourceSnapshot.known(x)&&w.projection.known()&&w.combine.known()&&w.combine.projection==w.projection&&w.unit!=nil&&w.equals.known()&&w.projection.factory==w.equals.keys.factories&&w.projection.sorts==w.equals.bools.sorts&&w.unit.sorts==w.projection.sorts&&w.assume!=nil&&w.assume.pairAuthority!=nil&&w.assume.pairAuthority.terms==w.equals.keys&&w.optionModule!=nil&&w.utilsModule!=nil&&w.config!=nil&&w.debug!=nil
}
type sourceSnapshotTermPair struct{first,second Term}
type sourceSnapshotTermTriple struct{first,second,equality Term}
type sourceSnapshotFunctionPair struct{first,second *sourceWorkerProducerSnapshotFunction}
func sourceSnapshotCreateTerms(x *DefaultSnapshotSupporter,s *State,snap Term,a0,a1 silver.Exp,v Verifier,infos *NoopAnalysisInfosT,w *sourceSnapshotCreatePairWitness)(*sourceSnapshotTermPair,bool){
 // Technical exact concrete receiver binding; no added original
 // getter. Same original private helper is shared by both verifiers.
 var base *sourceBaseVerifierOwner
 switch actual:=v.(type){
 case *WorkerVerifierImpl:if actual==nil||!sourceWorkerVerifierKnown(&actual.WorkerVerifierBase)||!sourceMethodExecutionStateKnown(s){return nil,false};base=actual.sourceBase
 case *DefaultMainVerifierImpl:if actual==nil||!sourceMainVerifierKnown(&actual.DefaultMainVerifierBase)||!sourceSpecificationStateKnown(s){return nil,false};base=actual.sourceBase
 default:return nil,false
 }
 if !w.known(x)||base.snapshot!=x||!sourceSnapshotProjectionInputKnown(snap)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Original actual snap==Unit, source stable Unit argument; selected
 // non-Unit normal branch only. Unused original s/a0/a1 unforced.
 unit,k:=sourceSnapshotUnitAccess(w.unit);if !k{return nil,false}
 same,k:=sourceTermKeyEqual(snap,unit,w.equals.keys);if !k||same{return nil,false}
 first,k:=sourceSnapshotProjectionApply(true,snap,w.projection);if !k{return nil,false}
 second,k:=sourceSnapshotProjectionApply(false,snap,w.projection);if !k{return nil,false}
 combined,k:=sourceSnapshotCombineApply(first,second,w.combine);if !k{return nil,false}
 eqModule,k:=sourceEqualsModule(w.equals);if !k{return nil,false}
 eq,k:=sourceEqualsApplySnapshot(eqModule,snap,combined,w.equals);if !k{return nil,false}
 // Original fresh triple then destructured result before independently
 // actual decider receiver and Option.when(current config debug).
 triple:=&sourceSnapshotTermTriple{first,second,eq}
 first,second,eq=triple.first,triple.second,triple.equality
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider||!w.assume.known(d)||!w.optionModule(){return nil,false}
 config,k:=w.config();if !k||config==nil||config!=base.config{return nil,false}
 debug,k:=w.debug(config);if !k||debug{return nil,false}
 if !sourceDeciderAssumeDebugNone(d,eq,sourceoption.None[DebugExp](),infos,w.assume){return nil,false}
 _,_=a0,a1
 return &sourceSnapshotTermPair{first,second},true
}
func sourceSnapshotCreateFunction(t Term,w *sourceSnapshotCreatePairWitness)(*sourceWorkerProducerSnapshotFunction,bool){
 // Original utils.toSf returns fresh closure retaining term, actual
 // called sort supplied later; original verifier argument ignored.
 if !w.utilsModule()||!sourceSnapshotProjectionKnown(t){return nil,false}
 f:=&sourceWorkerProducerSnapshotFunction{apply:func(sort Sort,_ *WorkerVerifierImpl)(Term,bool){return sourceTermConvertIdentity(t,sort,w.projection.factory)}};f.self=f
 return f,true
}
func sourceSnapshotCreatePair(x *DefaultSnapshotSupporter,s *State,sf *sourceWorkerProducerSnapshotFunction,a0,a1 silver.Exp,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,w *sourceSnapshotCreatePairWitness)(*sourceSnapshotFunctionPair,bool){
 if !w.known(x)||!sf.known(){return nil,false}
 // Original sf receiver and actual Snap argument before private
 // createSnapshotPair and original returned fresh tuple.
 sort,k:=sourceAtomicSort("Snap",w.projection.sorts);if !k{return nil,false}
 term,k:=sf.apply(sort,v);if !k{return nil,false}
 pair,k:=sourceSnapshotCreateTerms(x,s,term,a0,a1,v,infos,w);if !k||pair==nil{return nil,false}
 first,k:=sourceSnapshotCreateFunction(pair.first,w);if !k{return nil,false}
 second,k:=sourceSnapshotCreateFunction(pair.second,w);if !k{return nil,false}
 return &sourceSnapshotFunctionPair{first,second},true
}

type sourceMainSnapshotFunctionPair struct{first,second *sourceProducerSnapshotFunction}
func sourceMainSnapshotCreateFunction(t Term,w *sourceSnapshotCreatePairWitness)(*sourceProducerSnapshotFunction,bool){
 // Original toSf fresh closure independently for each returned snap,
 // actual sort supplied later; verifier argument intentionally unused.
 if !w.utilsModule()||!sourceSnapshotProjectionKnown(t){return nil,false}
 f:=&sourceProducerSnapshotFunction{apply:func(sort Sort,_ *DefaultMainVerifierImpl)(Term,bool){return sourceTermConvertIdentity(t,sort,w.projection.factory)}};f.self=f
 return f,true
}
func sourceMainSnapshotCreatePair(x *DefaultSnapshotSupporter,s *State,sf *sourceProducerSnapshotFunction,a0,a1 silver.Exp,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,w *sourceSnapshotCreatePairWitness)(*sourceMainSnapshotFunctionPair,bool){
 if !w.known(x)||!sf.known(){return nil,false}
 sort,k:=sourceAtomicSort("Snap",w.projection.sorts);if !k{return nil,false}
 term,k:=sf.apply(sort,v);if !k{return nil,false}
 pair,k:=sourceSnapshotCreateTerms(x,s,term,a0,a1,v,infos,w);if !k||pair==nil{return nil,false}
 first,k:=sourceMainSnapshotCreateFunction(pair.first,w);if !k{return nil,false}
 second,k:=sourceMainSnapshotCreateFunction(pair.second,w);if !k{return nil,false}
 return &sourceMainSnapshotFunctionPair{first,second},true
}
