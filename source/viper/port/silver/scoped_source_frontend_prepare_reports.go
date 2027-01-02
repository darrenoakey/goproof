// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Original reporter.Message.scala InvalidArgumentsReport and
// ExternalDependenciesReport retain actual List primary fields.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceFrontendInvalidArgumentsOwner struct{self *InvalidArgumentsReport;errors sourcewriterlist.List[AbstractError]}
func sourceFrontendInvalidArgumentsFields(x *InvalidArgumentsReport)(sourcewriterlist.List[AbstractError],bool){
 var no sourcewriterlist.List[AbstractError]
 if x==nil||x.sourceInvalid==nil{return no,false};o:=x.sourceInvalid
 return o.errors,o.self==x&&sourceProgramListMatches(o.errors,x.errors)
}
func newSourceFrontendInvalidArguments(signature string,errors sourcewriterlist.List[AbstractError])(*InvalidArgumentsReport,bool){
 if !errors.Known(){return nil,false}
 x:=NewInvalidArgumentsReport(signature,errors.Values())
 x.sourceInvalid=&sourceFrontendInvalidArgumentsOwner{x,errors}
 _,known:=sourceFrontendInvalidArgumentsFields(x);return x,known
}
type sourceFrontendExternalDepsOwner struct{self *ExternalDependenciesReport;deps sourcewriterlist.List[Dependency]}
func sourceFrontendExternalDepsFields(x *ExternalDependenciesReport)(sourcewriterlist.List[Dependency],bool){
 var no sourcewriterlist.List[Dependency]
 if x==nil||x.sourceDeps==nil{return no,false};o:=x.sourceDeps
 return o.deps,o.self==x&&sourceProgramListMatches(o.deps,x.deps)
}
func newSourceFrontendExternalDeps(deps sourcewriterlist.List[Dependency])(*ExternalDependenciesReport,bool){
 if !deps.Known(){return nil,false}
 x:=NewExternalDependenciesReport(deps.Values());x.sourceDeps=&sourceFrontendExternalDepsOwner{x,deps}
 _,known:=sourceFrontendExternalDepsFields(x);return x,known
}
