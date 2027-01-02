// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ConsumeRecord selected Boolean expression source owner.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodConsumeRecordOwner struct{self *ConsumeRecord;exp silver.Exp;state *State;assumptions *sourceBuiltinOrderedSet[Term]}
func sourceMethodConsumeRecordKnown(x *ConsumeRecord)bool{
 if x==nil||x.Self()!=x||x.sourceConsume==nil{return false};o:=x.sourceConsume
 return o.self==x&&sourceMethodBooleanContractKnown(o.exp)&&(sourceMethodExecutionStateKnown(o.state)||sourceSpecificationStateKnown(o.state))&&o.assumptions.known()&&x.value==o.exp&&x.state==o.state&&x.pcs==nil
}
func(x *ConsumeRecord)requireOrdinaryConsumeRecord(){if x.sourceConsume!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ConsumeRecord raw data held"})}}
func sourceMethodNewConsumeRecord(exp silver.Exp,s *State,p *LayeredPathConditionStack)(*ConsumeRecord,bool){
 if !sourceMethodBooleanContractKnown(exp)||!(sourceMethodExecutionStateKnown(s)||sourceSpecificationStateKnown(s))||!sourcePathStackKnown(p){return nil,false}
 x:=&ConsumeRecord{};x.InitSymbolicRecordBase(x);x.value=exp;x.state=s
 a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false};x.sourceConsume=&sourceMethodConsumeRecordOwner{self:x,exp:exp,state:s,assumptions:a}
 return x,sourceMethodConsumeRecordKnown(x)
}
