// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Evaluator.scala124–144 selected nonextended empty reserve heap
// state copies before and after ordinary expression evaluation.
package silicon
import "gobra-direct/viper/deps/scala21318treeseqmap"
func sourceEvaluatorEnterState(s *State,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!w.known(){return nil,false}
 o:=s.sourceInitialState
 // Original getEvalHeap nonextended returns same h; explicit Nil
 // reserveHeaps and false exhaleExt. Selected original already empty.
 if o.exhaleExt||!o.reserveHeaps.IsEmpty(){return nil,false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopy(s,old,o.heap,132,w)
}
func sourceEvaluatorLeaveState(s,original *State,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!sourceMethodExecutionStateKnown(original)||!w.known()||s.sourceInitialState.methodNested==nil||s.sourceInitialState.methodNested.kind!=132||s.sourceInitialState.methodNested.prior!=original{return nil,false}
 return sourceEvaluatorRestoreHeapState(s,original,w)
}
func sourceEvaluatorRestoreHeapState(s,original *State,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!sourceMethodExecutionStateKnown(original)||!w.known(){return nil,false}
 // Selected simple expression leaves state otherwise unchanged;
 // original possible-triggers guard false; h/reserve/exhale restored
 // from independent original state with exact empty/false owners.
 o,p:=s.sourceInitialState,original.sourceInitialState
 if o.recordPossible||o.exhaleExt||p.exhaleExt||!o.reserveHeaps.IsEmpty()||!p.reserveHeaps.IsEmpty()||o.heap!=p.heap{return nil,false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopy(s,old,p.heap,232,w)
}
