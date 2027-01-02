// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DeciderAssumeRecord primary Iterable and inherited id,
// null value/state/pcs, unchanged deferred toSimpleString.
package silicon
import "gobra-direct/viper/silver"
type sourceDeciderAssumeRecordOwner struct{self *DeciderAssumeRecord;terms *sourceBuiltinOrderedSet[Term]}
func sourceDeciderAssumeRecordKnown(x *DeciderAssumeRecord)bool{
 if x==nil||x.Self()!=x||x.sourceAssume==nil{return false};o:=x.sourceAssume
 return o.self==x&&o.terms.known()&&x.terms==nil&&x.value==nil&&x.state==nil&&x.pcs==nil
}
func(x *DeciderAssumeRecord)requireOrdinaryAssumeRecord(){if x.sourceAssume!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DeciderAssumeRecord raw data held"})}}
func sourceNewDeciderAssumeRecord(terms *sourceBuiltinOrderedSet[Term])(*DeciderAssumeRecord,bool){
 if !terms.known(){return nil,false}
 x:=&DeciderAssumeRecord{};x.InitSymbolicRecordBase(x)
 x.sourceAssume=&sourceDeciderAssumeRecordOwner{self:x,terms:terms}
 return x,sourceDeciderAssumeRecordKnown(x)
}
