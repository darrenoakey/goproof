// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// WellformednessCheckRecord original SymbolicRecord.id=-1, DataRecord
// untouched Lazies then retained conditions/state/pcs assumptions.
package silicon
import("gobra-direct/viper/silver")
type sourceMethodWellformednessRecordOwner struct{
 self *WellformednessCheckRecord
 conditions silver.SourceDomainSeq[silver.Exp]
 state *State
 assumptions *sourceBuiltinOrderedSet[Term]
}
func sourceMethodWellformednessRecordKnown(x *WellformednessCheckRecord)bool{
 if x==nil||x.Self()!=x||x.sourceWellformedness==nil{return false}
 o:=x.sourceWellformedness
 return o.self==x&&sourceWorkerContractKnown(o.conditions)&&sourceMethodVerifyStateKnown(o.state)&&o.assumptions.known()&&x.value==nil&&x.state==o.state&&x.pcs==nil&&x.conditions.IsEmpty()
}
func(x *WellformednessCheckRecord)requireOrdinaryWellformedness(){if x.sourceWellformedness!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WellformednessCheckRecord raw data held"})}}
func sourceMethodNewWellformednessRecord(conditions silver.SourceDomainSeq[silver.Exp],s *State,p *LayeredPathConditionStack)(*WellformednessCheckRecord,bool){
 if !sourceWorkerContractKnown(conditions)||!sourceMethodVerifyStateKnown(s)||!sourcePathStackKnown(p){return nil,false}
 x:=&WellformednessCheckRecord{};x.InitSymbolicRecordBase(x)
 // Original val value=null; conditions=v; state=s; pcs=p.assumptions.
 // LayeredPathConditionStack.assumptions retains allAssumptions.
 a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.state=s;x.sourceWellformedness=&sourceMethodWellformednessRecordOwner{self:x,conditions:conditions,state:s,assumptions:a}
 return x,sourceMethodWellformednessRecordKnown(x)
}
