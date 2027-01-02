// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProverAssertRecord.scala actual primary and inherited id,
// null value/state/pcs, statistics=None and untouched same String Lazy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceProverAssertRecordOwner struct{self *ProverAssertRecord;term Term;timeout sourceoption.Option[int32];statistics sourceoption.Option[any]}
func sourceProverAssertRecordKnown(x *ProverAssertRecord)bool{
 if x==nil||x.Self()!=x||x.sourceProverAssert==nil{return false};o:=x.sourceProverAssert
 return o.self==x&&sourcePathNonGlobalTermKnown(o.term)&&o.timeout.Known()&&o.statistics.Known()&&o.statistics.IsEmpty()&&x.term==o.term&&x.timeout.IsEmpty()&&x.statistics.IsEmpty()&&x.value==nil&&x.state==nil&&x.pcs==nil
}
func(x *ProverAssertRecord)requireOrdinaryProverAssertRecord(){if x.sourceProverAssert!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ProverAssertRecord raw owner held"})}}
func sourceNewProverAssertRecord(t Term,timeout sourceoption.Option[int32])(*ProverAssertRecord,bool){
 if !sourcePathNonGlobalTermKnown(t)||!timeout.Known(){return nil,false}
 x:=&ProverAssertRecord{term:t};x.InitSymbolicRecordBase(x)
 x.sourceProverAssert=&sourceProverAssertRecordOwner{self:x,term:t,timeout:timeout,statistics:sourceoption.None[any]()}
 return x,sourceProverAssertRecordKnown(x)
}
