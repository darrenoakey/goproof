// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SnapshotSupporter.scala78–157 optimalSnapshotSort.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSnapshotSortWitness struct{
 self *sourceSnapshotSortWitness
 supporter *DefaultSnapshotSupporter
 converter SymbolConverter
 factory *sourceSymbolSortFactory
 snapSort func()(Sort,bool)
 toSort func(SymbolConverter,silver.Type)(Sort,bool)
 sortEqual func(Sort,Sort)(bool,bool)
 fieldValueFunction func(Sort,string)(Sort,bool)
}
func(w *sourceSnapshotSortWitness)known(s *DefaultSnapshotSupporter)bool{return w!=nil&&w.self==w&&s!=nil&&s.Self()==s&&w.supporter==s&&s.sourceSnapshot==w&&w.converter!=nil&&w.converter==s.symbolConverter&&w.factory!=nil&&w.factory.converter==w.converter&&w.factory.known(w.factory.converter)&&w.snapSort!=nil&&w.toSort!=nil&&w.sortEqual!=nil&&w.fieldValueFunction!=nil}
func(w *sourceSnapshotSortWitness)snap(pure bool)(*sourcePredicateSnapSortPair,bool){sort,k:=w.snapSort();if !k||sort==nil{return nil,false};return &sourcePredicateSnapSortPair{sort,pure},true}
func sourceSnapshotVisitedContains(visited sourcewriterlist.List[string],name string)(bool,bool){
 if !visited.Known(){return false,false}
 for !visited.IsEmpty(){
  equal,k:=silver.SourceCauseStringEqual(visited.Head(),name);if !k{return false,false};if equal{return true,true}
  visited=visited.DropOne()
 }
 return false,true
}
func(w *sourceSnapshotSortWitness)pair(a1,a2 silver.Exp,bothPure func()(*sourcePredicateSnapSortPair,bool))(*sourcePredicateSnapSortPair,bool){
 isPure,k:=silver.ScopedSourceSiliconSnapshotPure(a1);if !k{return nil,false}
 if isPure{
  isPure,k=silver.ScopedSourceSiliconSnapshotPure(a2);if !k{return nil,false}
  if isPure{return bothPure()}
 }
 return w.snap(false)
}
func sourceOptimalSnapshotSort(s *DefaultSnapshotSupporter,a silver.Exp,program *silver.Program,w *sourceSnapshotSortWitness)(*sourcePredicateSnapSortPair,bool){
 if !w.known(s){return nil,false};if _,k:=silver.ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 return sourceOptimalSnapshotSortVisited(a,program,sourcewriterlist.Nil[string](),w)
}
func sourceOptimalSnapshotSortVisited(a silver.Exp,program *silver.Program,visited sourcewriterlist.List[string],w *sourceSnapshotSortWitness)(*sourcePredicateSnapSortPair,bool){
 // Original first guarded And, then independent wildcard purity guard.
 if _,isAnd:=a.(*silver.And);isAnd{
  pure,k:=silver.ScopedSourceSiliconSnapshotPure(a);if !k{return nil,false};if pure{return w.snap(false)}
 }
 pure,k:=silver.ScopedSourceSiliconSnapshotPure(a);if !k{return nil,false};if pure{return w.snap(true)}
 loc,matched,k:=silver.ScopedSourceSiliconSnapshotAccess(a);if !k{return nil,false}
 if matched{
  switch x:=loc.(type){
  case *silver.FieldAccess:
   field,k:=silver.ScopedSourceSiliconSnapshotField(x);if !k{return nil,false}
   sort,k:=w.toSort(w.converter,field.Typ());if !k||sort==nil{return nil,false};return &sourcePredicateSnapSortPair{sort,false},true
  case *silver.PredicateAccess:
   name,k:=silver.ScopedSourceSiliconSnapshotPredicateName(x);if !k{return nil,false}
   contains,k:=sourceSnapshotVisitedContains(visited,name);if !k{return nil,false}
   if contains{return w.snap(false)}
   name,k=silver.ScopedSourceSiliconSnapshotPredicateName(x);if !k{return nil,false}
   pred,k:=silver.ScopedSourceSiliconSnapshotFindPredicate(program,name);if !k{return nil,false}
   body,k:=silver.ScopedSourceSiliconPredicateSnapBody(pred);if !k||!body.Known(){return nil,false}
   if body.IsEmpty(){return w.snap(false)}
   value:=body.Get()
   name,k=silver.ScopedSourceSiliconSnapshotPredicateName(x);if !k{return nil,false}
   return sourceOptimalSnapshotSortVisited(value,program,sourcewriterlist.Cons(name,visited),w)
  case *silver.MagicWand:return w.snap(false)
  default:return nil,false
  }
 }
 switch x:=a.(type){
 case *silver.Implies:return sourceOptimalSnapshotSortVisited(x.Right(),program,visited,w)
 case *silver.And:
  left,right:=x.Left(),x.Right()
  return w.pair(left,right,func()(*sourcePredicateSnapSortPair,bool){return w.snap(false)})
 case *silver.CondExp:
  left,right:=x.Thn(),x.Els()
  return w.pair(left,right,func()(*sourcePredicateSnapSortPair,bool){
   first,k:=sourceOptimalSnapshotSortVisited(left,program,visited,w);if !k{return nil,false}
   second,k:=sourceOptimalSnapshotSortVisited(right,program,visited,w);if !k{return nil,false}
   equal,k:=w.sortEqual(first.sort,second.sort);if !k{return nil,false}
   sort:=first.sort
   if !equal{sort,k=w.snapSort();if !k||sort==nil{return nil,false}}
   pure:=first.pure&&second.pure;if pure{return nil,false} // original assertion failure path held
   return &sourcePredicateSnapSortPair{sort,pure},true
  })
 }
 qpf,qp,k:=silver.ScopedSourceSiliconSnapshotQPField(a);if !k{return nil,false}
 if qp{
  field,k:=silver.ScopedSourceSiliconSnapshotQPFieldLocation(qpf);if !k{return nil,false}
  sort,k:=w.toSort(w.converter,field.Typ());if !k||sort==nil{return nil,false}
  field,k=silver.ScopedSourceSiliconSnapshotQPFieldLocation(qpf);if !k{return nil,false}
  value,k:=w.fieldValueFunction(sort,field.Name());if !k||value==nil{return nil,false}
  return &sourcePredicateSnapSortPair{value,false},true
 }
 return w.snap(false)
}
