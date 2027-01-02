// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Utils.scala28–34,119–126 original selected BigAnd retained List
// mapReduceLeft, including eagerly evaluated unused TrueLit unit.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceProducerBigAndWitness struct{
 self *sourceProducerBigAndWitness
 astModule,identityDefault,utilsModule,trueModule,trueInfoDefault,trueTrafoDefault,trueClass,andModule,andTrafoDefault,andClass func()bool
 emptyPositionDefault func()(silver.Position,bool)
}
func(w *sourceProducerBigAndWitness)known()bool{return w!=nil&&w.self==w&&w.astModule!=nil&&w.identityDefault!=nil&&w.utilsModule!=nil&&w.trueModule!=nil&&w.trueInfoDefault!=nil&&w.trueTrafoDefault!=nil&&w.trueClass!=nil&&w.andModule!=nil&&w.andTrafoDefault!=nil&&w.andClass!=nil&&w.emptyPositionDefault!=nil}
func sourceProducerBigAnd(as sourcewriterlist.List[silver.Exp],w *sourceProducerBigAndWitness)(silver.Exp,bool){
 // Original ast module retained by caller before as.tail; actual
 // omitted f and emptyPos defaults then Utils.mapReduceLeft receiver.
 if !w.known()||!as.Known()||!w.identityDefault(){return nil,false}
 pos,k:=w.emptyPositionDefault();if !k||pos!=silver.NoPosition||!w.utilsModule(){return nil,false}
 // Original strict unit argument TrueLit()(emptyPos), even nonempty.
 if !w.trueModule()||!w.trueInfoDefault()||!w.trueTrafoDefault()||!w.trueClass(){return nil,false}
 unit:=silver.NewTrueLit(pos,silver.NoInfo,silver.NoTrafos)
 if as.IsEmpty(){return unit,true}
 // Original it.map(identity) complete strict List before reduceLeft.
 mapped,k:=sourcewriterlist.MapQualified(as,func(e silver.Exp)(silver.Exp,bool){return e,sourceMethodBooleanContractKnown(e)});if !k{return nil,false}
 it,k:=sourcewriterlist.NewSourceListIterator(mapped);if !k{return nil,false}
 more,k:=it.HasNext();if !k||!more{return nil,false}
 result,k:=it.Next();if !k{return nil,false}
 for{
  more,k:=it.HasNext();if !k{return nil,false};if !more{return result,true}
  next,k:=it.Next();if !k||!w.andModule(){return nil,false}
  // Original And(e0,e1)(e0.pos,e0.info) omitted errT default.
  left:=result;pos,info:=left.Pos(),left.Info();if !w.andTrafoDefault()||!w.andClass(){return nil,false}
  result=silver.NewAnd(left,next,pos,info,silver.NoTrafos)
 }
}
