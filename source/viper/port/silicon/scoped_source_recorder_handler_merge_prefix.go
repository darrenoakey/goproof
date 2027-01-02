// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala49–65 actual singleton recorder merge and assignment
// prefix. Publication/phase change and remaining symbol updates held.
package silicon
import "gobra-direct/viper/deps/sourcewritervec"

type sourceRecorderHandlerMergePending struct{
 self *sourceRecorderHandlerMergePending
 owner *sourceRecorderHandlerOwner
 recorder *ActualFunctionRecorder
 noop *NoopFunctionRecorderT
 symbolsStarted,symbolsComplete bool
}
func sourceRecorderHandlerMergePrefix(data *FunctionData,recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder])(*sourceRecorderHandlerMergePending,bool){
 if !sourceFunctionDataInitialKnown(data){return nil,false}
 return sourceRecorderHandlerMergeSingleton(data,recorders)
}
func sourceRecorderHandlerMergeSingleton(data *FunctionData,recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder])(*sourceRecorderHandlerMergePending,bool){
 if !(sourceFunctionDataInitialKnown(data)||sourceFunctionDataPhaseOneKnown(data))||!recorders.Known()||recorders.Len()!=1{return nil,false}
 o:=data.FunctionRecorderHandlerBase.sourceRecorderHandler
 // Original recorders.tail evaluated before independent recorders.head.
 tail,k:=sourcewritervec.Tail(recorders);if !k{return nil,false}
 head:=recorders.At(0)
 // Original foldLeft indexed sequence path captures length before loop;
 // selected Vector0 has no merge callback and returns the same head.
 if tail.Len()!=0{return nil,false}
 merged,k:=head.(*ActualFunctionRecorder);if !k||!sourceActualRecorderKnown(merged)||merged.sourceActualRecorder.data.data!=data{return nil,false}
 // Mutation starts at original assignment; no retry, phase increment or
 // partially initialized completion on technical failure.
 o.mergeStarted=true
 loc,k:=sourceActualRecorderLocToSnap(merged);if !k{return nil,false}
 o.locToSnap=loc
 fapp,k:=sourceActualRecorderFappToSnap(merged);if !k{return nil,false}
 o.fappToSnap=fapp
 sets:=&merged.sourceActualRecorder.sets
 o.freshFvfsAndDomains=sets[0]
 o.freshPermMaps=sets[1]
 o.freshFieldInvs=sets[2]
 o.freshConstrainedVars=sets[3]
 o.freshConstraints=sets[4]
 o.freshSnapshots=sets[5]
 o.freshPathSymbols=sets[6]
 o.freshMacros=sets[7]
 p:=&sourceRecorderHandlerMergePending{owner:o,recorder:merged};p.self=p
 return p,true
}
