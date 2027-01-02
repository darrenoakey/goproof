// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Store.scala45–47 original apply and getExp selected actual marked
// LocalVar and retained typed TreeSeqMap owner.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
func sourceEvaluatorStoreTerm(s *MapBackedStore,x *silver.LocalVar)(Term,bool){
 if !sourceStateStoreKnown(s)||!silver.SourceLocalVarAdmitted(x){return nil,false}
 // Original map(key)._1: actual immutable Map.apply, then retained
 // source Tuple2 first field. Missing original exception held.
 p,k:=s.sourceStore.values.Apply(x);if !k||p==nil||!sourceSelectedTermKnown(p.term){return nil,false}
 return p.term,true
}
func sourceEvaluatorStoreExp(s *MapBackedStore,x *silver.LocalVar)(sourceoption.Option[silver.Exp],bool){
 var no sourceoption.Option[silver.Exp]
 if !sourceStateStoreKnown(s)||!silver.SourceLocalVarAdmitted(x){return no,false}
 // Original independent map.get(key).flatMap(_._2). None returns
 // canonical None; Some retains the exact inner Option.
 p,k:=s.sourceStore.values.Get(x);if !k{return no,false};if p.IsEmpty(){return sourceoption.None[silver.Exp](),true}
 pair:=p.Get();if pair==nil||!pair.exp.Known(){return no,false}
 return pair.exp,true
}
