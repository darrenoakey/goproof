// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Program.scala43–51 actual eight independent Check regions,
// source List concatenation and same original check Lazy.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceProgramCheck(p *Program)[]*ConsistencyError{
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program Check owner"})}
 o:=p.sourceProgram
 result,known:=p.check.GetQualified(func()([]*ConsistencyError,bool){
    errors,known:=sourceContextDependentConsistency(p,p);if !known{return nil,false}
    noRecurses,known:=sourceNoFunctionRecursesViaPreconditions(p);if !known{return nil,false}
    errors=sourcewriterlist.Concat(errors,noRecurses)
    // Actual original public getters each force their distinct source
    // lazy, then consume its retained List (native result is checked
    // correspondence only). Preserve independent demand/concat order.
    native:=p.CheckMethodCallsAreValid()
    if !sourceProgramListMatches(o.methodApplications,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.methodApplications)
    native=p.CheckFunctionApplicationsAreValid()
    if !sourceProgramListMatches(o.functionApplications,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.functionApplications)
    native=p.CheckDomainFunctionApplicationsAreValid()
    if !sourceProgramListMatches(o.domainApplications,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.domainApplications)
    native=p.CheckPredicateAccessesAreValid()
    if !sourceProgramListMatches(o.predicateApplications,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.predicateApplications)
    native=p.CheckAbstractPredicatesUsage()
    if !sourceProgramListMatches(o.abstractUsage,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.abstractUsage)
    native=p.CheckIdentifiers()
    if !sourceProgramListMatches(o.identifierErrors,native){return nil,false}
    errors=sourcewriterlist.Concat(errors,o.identifierErrors)
    o.check=errors;return errors.Values(),true
 },func(native []*ConsistencyError)bool{return sourceProgramListMatches(o.check,native)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program Check"})};return result
}
