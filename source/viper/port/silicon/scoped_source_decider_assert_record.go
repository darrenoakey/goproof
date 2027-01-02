// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DeciderAssertRecord original term/timeout retained primary, null
// value/state/pcs and inherited id/Lazy. Selected actual source term.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceDeciderAssertRecordOwner struct{self *DeciderAssertRecord;term Term;timeout sourceoption.Option[int32]}
func sourceDeciderAssertRecordKnown(x *DeciderAssertRecord)bool{
 if x==nil||x.Self()!=x||x.sourceAssert==nil{return false};o:=x.sourceAssert
 return o.self==x&&sourcePathNonGlobalTermKnown(o.term)&&o.timeout.Known()&&x.term==o.term&&x.timeout.IsEmpty()&&x.value==nil&&x.state==nil&&x.pcs==nil
}
func(x *DeciderAssertRecord)requireOrdinaryAssertRecord(){if x.sourceAssert!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DeciderAssertRecord native raw data held"})}}
func sourceNewDeciderAssertRecord(t Term,timeout sourceoption.Option[int32])(*DeciderAssertRecord,bool){
 if !sourcePathNonGlobalTermKnown(t)||!timeout.Known(){return nil,false}
 x:=&DeciderAssertRecord{term:t};x.InitSymbolicRecordBase(x)
 x.sourceAssert=&sourceDeciderAssertRecordOwner{self:x,term:t,timeout:timeout}
 return x,sourceDeciderAssertRecordKnown(x)
}
