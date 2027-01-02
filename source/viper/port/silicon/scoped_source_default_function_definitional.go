// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionEncoding.scala65–71 selected actual default definitional
// quantification with no predicate-trigger applications.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceDefaultFunctionDefinitional(x *DefaultFunctionEncoding,data *FunctionData,body Term,predicateTriggers sourcewriterlist.List[*App],w *sourceQuantificationEffects)(Term,bool){
 if !sourceDefaultFunctionEncodingKnown(x)||!sourceFunctionDataPhaseTwoKnown(data)||data.functionEncoding!=x||!sourceSelectedTermKnown(body)||!predicateTriggers.Known()||!predicateTriggers.IsEmpty()||!w.known(){return nil,false}
 // Original complete predicateTriggers.map empty actual List.
 actual,k:=sourcewriterlist.MapQualified(predicateTriggers,func(*App)(*Trigger,bool){return nil,false});if !k{return nil,false}
 // Independent Seq receiver before Trigger(functionApplication).
 seq:=x.sourceDefaultEncoding.supporter
 if !seq.seqModule()||!sourceTriggerModule(w.transform.trigger){return nil,false}
 t,k:=sourceTriggerApplyTerm(data.sourceFunctionPrefix.applications.function,w.transform.trigger);if !k||!seq.seqVarargs(){return nil,false}
 first:=sourcewriterlist.Literal(t)
 all:=sourcewriterlist.Concat(first,actual)
 // Original Seq overload receiver before data.arguments, body, allTriggers.
 f,k:=sourceForallModule(w.forall);if !k{return nil,false}
 return sourceForallApplyTriggers(f,data.sourceFunctionPrefix.arguments.arguments,body,all,w)
}
