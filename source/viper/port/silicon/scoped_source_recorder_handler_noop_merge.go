// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala49–65 actual singleton List Noop recorder branch.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
func sourcePredicateNoopMergePrefix(data *PredicateData,recorders sourcewriterlist.List[FunctionRecorder])(*sourceRecorderHandlerMergePending,bool){
 if data==nil||data.sourcePredicateData==nil||data.sourcePredicateData.self!=data||!sourceRecorderHandlerInitiallyKnown(&data.FunctionRecorderHandlerBase,data)||!recorders.Known()||recorders.IsEmpty(){return nil,false}
 // Original tail then independent head, LinearSeq.foldLeft empty
 // coll never demands op/element/tail; exact same Noop singleton.
 tail,k:=sourcewriterlist.DropOne(recorders);if !k{return nil,false}
 head,k:=sourcewriterlist.Head(recorders);if !k||!tail.IsEmpty(){return nil,false}
 merged,k:=head.(*NoopFunctionRecorderT);if !k||!sourceNoopRecorderKnown(merged){return nil,false}
 o:=data.FunctionRecorderHandlerBase.sourceRecorderHandler;o.mergeStarted=true
 r:=merged.sourceNoop
 // Original independent retained Noop val getters (not exprToSnap
 // map allocation of ActualFunctionRecorder).
 o.locToSnap=r.maps[3]
 o.fappToSnap=r.maps[1]
 sets:=&r.sets
 o.freshFvfsAndDomains=sets[0];o.freshPermMaps=sets[1];o.freshFieldInvs=sets[2]
 o.freshConstrainedVars=sets[3];o.freshConstraints=sets[4];o.freshSnapshots=sets[5]
 o.freshPathSymbols=sets[6];o.freshMacros=sets[7]
 pending:=&sourceRecorderHandlerMergePending{owner:o,noop:merged};pending.self=pending
 return pending,true
}
