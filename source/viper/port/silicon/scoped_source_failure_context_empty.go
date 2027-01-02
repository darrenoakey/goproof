// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Verification.scala109–132 actual selected empty FailureContext
// retained primary List/Option owners and same original String Lazies.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceSiliconFailureContextOwner struct{
 self *SiliconFailureContext
 branches sourcewriterlist.List[silver.Exp]
 counter sourceoption.Option[silver.Counterexample]
 reason sourceoption.Option[string]
 knownStrings [4]bool
}
func(x *SiliconFailureContext)ScopedSourceEmptyFailureContextKnown()bool{
 if x==nil||x.sourceContext==nil{return false};o:=x.sourceContext
 return o.self==x&&o.branches.Known()&&o.branches.IsEmpty()&&o.counter.Known()&&o.counter.IsEmpty()&&o.reason.Known()&&o.reason.IsEmpty()&&len(x.branchConditions)==0&&x.counterExample.IsEmpty()&&x.reasonUnknown.IsEmpty()
}
func(x *SiliconFailureContext)requireOrdinaryFailureContext(){if x.sourceContext!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source failure context raw projection held"})}}
func sourceNewSiliconEmptyFailureContext(branches sourcewriterlist.List[silver.Exp],counter sourceoption.Option[silver.Counterexample],reason sourceoption.Option[string])(*SiliconFailureContext,bool){
 if !branches.Known()||!branches.IsEmpty()||!counter.Known()||!counter.IsEmpty()||!reason.Known()||!reason.IsEmpty(){return nil,false}
 x:=&SiliconFailureContext{};x.sourceContext=&sourceSiliconFailureContextOwner{self:x,branches:branches,counter:counter,reason:reason}
 return x,x.ScopedSourceEmptyFailureContextKnown()
}
func sourceSiliconFailureContextString(x *SiliconFailureContext,kind int)(string,bool){
 if !x.ScopedSourceEmptyFailureContextKnown()||kind<1||kind>4{return "",false};o:=x.sourceContext
 var cell *rt.Lazy[string];switch kind{case 1:cell=&x.branchConditionStr;case 2:cell=&x.counterExampleStr;case 3:cell=&x.reasonUnknownStr;case 4:cell=&x.toString}
 return cell.GetQualified(func()(string,bool){
  var value string
  switch kind{
  case 1:if !o.branches.IsEmpty(){return "",false}
  case 2:if !o.counter.IsEmpty(){return "",false}
  case 3:if !o.reason.IsEmpty(){return "",false}
  case 4:
   a,k:=sourceSiliconFailureContextString(x,1);if !k{return "",false};b,k:=sourceSiliconFailureContextString(x,2);if !k{return "",false};c,k:=sourceSiliconFailureContextString(x,3);if !k{return "",false};value=a+b+c
  }
  o.knownStrings[kind-1]=true;return value,true
 },func(value string)bool{return o.knownStrings[kind-1]&&value==""})
}
