// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Decider.scala526–530 and Utils.scala25, selected debug false.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
func sourceDefaultDeciderFreshLocal(x *DefaultDeciderT,v *silver.LocalVar,w *sourceDeciderFreshVarWitness,sorts *sourceSymbolSortFactory)(*sourceStateStorePair,bool){
 if !w.known(x)||!silver.SourceLocalVarAdmitted(v){return nil,false}
 provider:=x.sourceDecider.witness.provider.self_
 withExp:=provider.DebugMode();if withExp{return nil,false}
 // Original fresh argument v.name then actual converter receiver,
 // v.typ and complete toSort; Option.when(false) does not force body.
 name:=v.Name()
 c,k:=provider.SymbolConverter().(*DefaultSymbolConverterImpl);if !k||!sorts.known(c){return nil,false}
 sort,k:=sourceSymbolConverterToSort(c,v.Typ(),sorts);if !k{return nil,false}
 term,k:=sourceDefaultDeciderFreshVar(x,name,sort,sourceoption.None[silver.PType](),w);if !k{return nil,false}
 // Original independent fresh Tuple2, selected None and covariant
 // retained Scala Option[LocalVarWithVersion] → Option[Exp].
 exp:=sourceoption.None[*silver.LocalVarWithVersion]()
 widened,k:=sourceoption.CovariantView[*silver.LocalVarWithVersion,silver.Exp](exp);if !k{return nil,false}
 return &sourceStateStorePair{term:term,exp:widened},true
}
type sourceFreshSnapshotWitness struct{
 self *sourceFreshSnapshotWitness
 main *DefaultMainVerifierImpl
 varFresh *sourceDeciderFreshVarWitness
 utilsModule func()bool
 modules *sourceAtomicSortModuleWitness
 currentConfig func()(*Config,bool)
 enableDebugging func(*Config)(bool,bool)
}
func(w *sourceFreshSnapshotWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&m!=nil&&sourceMainVerifierKnown(&m.DefaultMainVerifierBase)&&w.varFresh!=nil&&w.utilsModule!=nil&&w.modules!=nil&&w.currentConfig!=nil&&w.enableDebugging!=nil}
func sourceFreshSnapshotSnap(m *DefaultMainVerifierImpl,w *sourceFreshSnapshotWitness)(*Var,bool){
 if !w.known(m)||!w.utilsModule(){return nil,false}
 // Original freshSnap def returns function; actual stable Snap then v
 // are its arguments, and body obtains decider before config option.
 sort,k:=sourceAtomicSort("Snap",w.modules);if !k{return nil,false}
 d,k:=m.Decider().(*DefaultDeciderT);if !k||!w.varFresh.known(d){return nil,false}
 cfg,k:=w.currentConfig();if !k||cfg!=m.sourceMain.config{return nil,false}
 debug,k:=w.enableDebugging(cfg);if !k||debug{return nil,false}
 return sourceDefaultDeciderFreshAnonymous(d,sort,sourceoption.None[silver.PType](),w.varFresh)
}
