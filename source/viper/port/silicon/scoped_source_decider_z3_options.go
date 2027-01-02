// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected ProverStdIO.setOption and Decider option map callbacks.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
func sourceZ3ProverSetOption(x *Z3ProverStdIOImpl,name,value string,w *sourceZ3OperationEffects)(string,scala21318treeseqmap.SourceTreeSeqKey,bool){
 var no scala21318treeseqmap.SourceTreeSeqKey
 run,k:=sourceZ3OperationsInputs(x,w);if !k||w.optionValue==nil{return "",no,false};if same,k:=silver.SourceCauseStringEqual(name,name);!k||!same{return "",no,false};if same,k:=silver.SourceCauseStringEqual(value,value);!k||!same{return "",no,false}
 // Original write get-option then actual old String read and independent
 // unsupported comparison. Actual thrown unsupported branch held.
 if !sourceZ3WriteLine(run,"(get-option :"+name+")",w){return "",no,false}
 old,k:=sourceZ3ReadLine(run,w);if !k{return "",no,false}
 unsupported,k:=silver.SourceCauseStringEqual(old,"unsupported");if !k||unsupported{return "",no,false}
 // Witness same actual read occurrence, not a second read or new String.
 retained,k:=w.optionValue(run,old);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(retained,old){return "",no,false}
 if !sourceZ3ProverEmit(x,"(set-option :"+name+" "+value+")",w){return "",no,false}
 return old,retained,true
}
func sourceDeciderOptionProver(x *DefaultDeciderT)(*Z3ProverStdIOImpl,*sourceZ3OperationEffects,bool){
 if !sourceDefaultDeciderKnown(x){return nil,nil,false};prover,k:=x.prover_.(*Z3ProverStdIOImpl);if !k||prover!=x.sourceDecider.prover{return nil,nil,false}
 w,k:=sourceZ3BoundOperations(prover);return prover,w,k
}
func sourceDefaultDeciderSetProverOptions(x *DefaultDeciderT,options *scala21318treeseqmap.ConfigTreeSeqMap)bool{
 if !sourceDefaultDeciderKnown(x)||!scala21318treeseqmap.SourceConfigMapKnown(options){return false};o:=x.sourceDecider.options
 if o.pendingMap!=nil||o.pendingReset!=nil||!scala21318treeseqmap.SourceConfigMapKnown(o.options)||!scala21318treeseqmap.SourceConfigMapKnown(o.reset){return false}
 // Original first assignment before actual strict map and fresh result.
 o.options=o.options.ConcatMap(options);mapped:=o.options.BeginStrictMapPrefix()
 for{
  input,more:=mapped.NextCallbackInput();if !more{break}
  name,value,k:=input.SourceTexts();if !k{return false}
  // Original key occurrence retained by input, actual _prover receiver
  // independently demanded per callback before actual setter.
  o.pendingMap=mapped;o.pendingInput=input
  prover,w,k:=sourceDeciderOptionProver(x);if !k{return false};o.pendingProver=prover
  old,retained,k:=sourceZ3ProverSetOption(prover,name,value,w);if !k||!mapped.CompleteCallbackResult(input,retained,old){return false}
  o.pendingMap=nil;o.pendingInput=nil;o.pendingProver=nil
 }
 resetOptions:=mapped.ResultAfterExhaustion()
 o.reset=resetOptions.ConcatMap(o.reset);return true
}
func sourceDefaultDeciderGetProverOptions(x *DefaultDeciderT)(*scala21318treeseqmap.ConfigTreeSeqMap,bool){
 if !sourceDefaultDeciderKnown(x){return nil,false};m:=x.sourceDecider.options.options;return m,scala21318treeseqmap.SourceConfigMapKnown(m)
}
func sourceDefaultDeciderResetProverOptions(x *DefaultDeciderT)bool{
 if !sourceDefaultDeciderKnown(x){return false};owner:=x.sourceDecider;o:=owner.options;w:=owner.witness
 if o.pendingMap!=nil||o.pendingReset!=nil||!scala21318treeseqmap.SourceConfigMapKnown(o.reset){return false}
 // Original actual TreeSeqMap.foreach iterator, discarded old values.
 it:=o.reset.Iterator()
 for it.HasNext(){
  input:=it.Next();name,value,k:=input.SourceTexts();if !k{return false}
  o.pendingReset=it;o.pendingResetInput=input
  prover,ops,k:=sourceDeciderOptionProver(x);if !k{return false};o.pendingResetProver=prover
  if _,_,k=sourceZ3ProverSetOption(prover,name,value,ops);!k{return false}
  o.pendingReset=nil;o.pendingResetInput=nil;o.pendingResetProver=nil
 }
 // Original two independently demanded package Map.empty values
 // with same actual canonical insertion owner.
 reset,k:=w.mapEmpty();if !k||reset==nil{return false};same,k:=w.mapSame(owner.mapIdentity,reset);if !k||!same{return false}
 resetMap:=scala21318treeseqmap.EmptyConfigMap();if !w.mapProjection(reset,resetMap){return false};o.reset=resetMap
 options,k:=w.mapEmpty();if !k||options==nil{return false};same,k=w.mapSame(owner.mapIdentity,options);if !k||!same{return false}
 mapValue:=scala21318treeseqmap.EmptyConfigMap();if !w.mapProjection(options,mapValue){return false};o.options=mapValue
 return true
}
