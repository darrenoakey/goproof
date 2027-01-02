// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Frontend.Result.Fail and reporter.Message warnings case classes
// retain actual selected List values; native public projections held.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceFrontendFailOwner struct{self *Fail;errors sourcewriterlist.List[AbstractError]}
func sourceFrontendFailFields(x *Fail)(sourcewriterlist.List[AbstractError],bool){
 var no sourcewriterlist.List[AbstractError]
 if x==nil||x.sourceFail==nil{return no,false};o:=x.sourceFail
 return o.errors,o.self==x&&sourceProgramListMatches(o.errors,x.errors)
}
func newSourceFrontendFail(errors sourcewriterlist.List[AbstractError])(*Fail,bool){
 if !errors.Known(){return nil,false}
 x:=NewFail(errors.Values());x.sourceFail=&sourceFrontendFailOwner{x,errors}
 _,known:=sourceFrontendFailFields(x);return x,known
}
type sourceFrontendParsingWarningsOwner struct{self *WarningsDuringParsing;warnings sourcewriterlist.List[ParseReport]}
func sourceFrontendParsingWarningFields(x *WarningsDuringParsing)(sourcewriterlist.List[ParseReport],bool){
 var no sourcewriterlist.List[ParseReport]
 if x==nil||x.sourceWarnings==nil{return no,false};o:=x.sourceWarnings
 return o.warnings,o.self==x&&sourceProgramListMatches(o.warnings,x.warnings)
}
func newSourceFrontendParsingWarnings(warnings sourcewriterlist.List[ParseReport])(*WarningsDuringParsing,bool){
 if !warnings.Known(){return nil,false}
 x:=NewWarningsDuringParsing(warnings.Values());x.sourceWarnings=&sourceFrontendParsingWarningsOwner{x,warnings}
 _,known:=sourceFrontendParsingWarningFields(x);return x,known
}
type sourceFrontendTypeWarningsOwner struct{self *WarningsDuringTypechecking;warnings sourcewriterlist.List[*TypecheckerWarning]}
func sourceFrontendTypeWarningFields(x *WarningsDuringTypechecking)(sourcewriterlist.List[*TypecheckerWarning],bool){
 var no sourcewriterlist.List[*TypecheckerWarning]
 if x==nil||x.sourceWarnings==nil{return no,false};o:=x.sourceWarnings
 return o.warnings,o.self==x&&sourceProgramListMatches(o.warnings,x.warnings)
}
func newSourceFrontendTypeWarnings(warnings sourcewriterlist.List[*TypecheckerWarning])(*WarningsDuringTypechecking,bool){
 if !warnings.Known(){return nil,false}
 x:=NewWarningsDuringTypechecking(warnings.Values());x.sourceWarnings=&sourceFrontendTypeWarningsOwner{x,warnings}
 _,known:=sourceFrontendTypeWarningFields(x);return x,known
}
