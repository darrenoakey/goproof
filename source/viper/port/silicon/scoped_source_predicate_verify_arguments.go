// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// PredicateVerificationUnit.scala89–110 selected actual List formals
// and false simplified unfolds, original NoopFunctionRecorder.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")

type sourcePredicateVerifyArgumentsWitness struct{
 self *sourcePredicateVerifyArgumentsWitness
 supporter *PredicateSupporterObjT
 fresh *sourceFreshSnapshotWitness
 sorts *sourceSymbolSortFactory
 config func()(*Config,bool)
 simplified func(*Config)(bool,bool)
}
func(w *sourcePredicateVerifyArgumentsWitness)known(x *PredicateSupporterObjT)bool{
 if w==nil||w.self!=w||w.supporter!=x||!sourcePredicateSupporterKnown(x)||w.config==nil||w.simplified==nil||w.sorts==nil{return false}
 m,k:=x.verifier.(*DefaultMainVerifierImpl);return k&&x==m.sourceMain.predicate&&w.fresh.known(m)
}
type sourcePredicateVerifyArguments struct{
 self *sourcePredicateVerifyArguments
 supporter *PredicateSupporterObjT
 predicate *silver.Predicate
 state *State
 snap *Var
 pairs sourcewriterlist.List[*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]]
 recorder *NoopFunctionRecorderT
}
func sourcePredicateVerifyArgumentValues(x *PredicateSupporterObjT,sInit *State,predicate *silver.Predicate,w *sourcePredicateVerifyArgumentsWitness)(*sourcePredicateVerifyArguments,bool){
 if !w.known(x)||!sourceInitialStateKnown(sInit)||sInit.sourceInitialState.args.member.Get()!=predicate{return nil,false}
 // Actual independent complete formals.map(_.localVar) before
 // freshSnap then second independent strict map.
 formal,k:=silver.ScopedSourceSiliconPredicateSnapMapFormals(predicate,func(f *silver.LocalVarDecl)(*silver.LocalVar,bool){if f==nil||f.Self()!=f{return nil,false};v:=f.LocalVar();return v,silver.SourceLocalVarAdmitted(v)});if !k{return nil,false}
 ins,k:=silver.ScopedSourceSiliconDomainSeqList(formal);if !k{return nil,false}
 m:=x.verifier.(*DefaultMainVerifierImpl)
 snap,k:=sourceFreshSnapshotSnap(m,w.fresh);if !k{return nil,false}
 pairs,k:=sourcewriterlist.MapQualified(ins,func(v *silver.LocalVar)(*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair],bool){
  d,k:=m.Decider().(*DefaultDeciderT);if !k{return nil,false}
  value,k:=sourceDefaultDeciderFreshLocal(d,v,w.fresh.varFresh,w.sorts);if !k{return nil,false}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:v,Value:value},true
 });if !k{return nil,false}
 cfg,k:=w.config();if !k||cfg!=m.sourceMain.config{return nil,false}
 simplified,k:=w.simplified(cfg);if !k||simplified{return nil,false}
 // Original !enableSimplifiedUnfolds selects independent actual
 // singleton module even when prior State already holds that object.
 recorder,k:=sourceNoopFunctionRecorder(sInit.sourceInitialState.w.recorder);if !k{return nil,false}
 r:=&sourcePredicateVerifyArguments{supporter:x,predicate:predicate,state:sInit,snap:snap,pairs:pairs,recorder:recorder};r.self=r
 return r,true
}
