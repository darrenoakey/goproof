// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProduceRecord selected Boolean expression source ownership.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodProduceRecordOwner struct{self *ProduceRecord;exp silver.Exp;state *State;assumptions *sourceBuiltinOrderedSet[Term]}
func sourceMethodProduceRecordKnown(x *ProduceRecord)bool{
 if x==nil||x.Self()!=x||x.sourceProduce==nil{return false};o:=x.sourceProduce
 return o.self==x&&sourceMethodBooleanExpressionKnown(o.exp)&&sourceMethodExecutionStateKnown(o.state)&&o.assumptions.known()&&x.value==o.exp&&x.state==o.state&&x.pcs==nil
}
func(x *ProduceRecord)requireOrdinaryProduceRecord(){if x.sourceProduce!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ProduceRecord raw data held"})}}
func sourceMethodNewProduceRecord(e silver.Exp,s *State,p *LayeredPathConditionStack)(*ProduceRecord,bool){
 if !sourceMethodBooleanExpressionKnown(e)||!sourceMethodExecutionStateKnown(s)||!sourcePathStackKnown(p){return nil,false}
 x:=&ProduceRecord{};x.InitSymbolicRecordBase(x);x.value=e;x.state=s
 a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.sourceProduce=&sourceMethodProduceRecordOwner{self:x,exp:e,state:s,assumptions:a}
 return x,sourceMethodProduceRecordKnown(x)
}
