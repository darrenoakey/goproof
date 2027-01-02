// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Program.scala98–145 actual Function/Predicate application
// checks independently iterate complete original Program queue.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceProgramFunctionApplications(p *Program)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 s:=sourcewriterlist.Nil[*ConsistencyError]()
 iterator,known:=sourceProgramIterator(p);if !known{return no,false}
 for{
    n,more,known:=iterator.next();if !known{return no,false};if !more{return s,true}
    app,ok:=n.(*FuncApp);if !ok{continue}
    name:=app.Funcname()
    args,known:=sourceProgramFunctionAppArgs(app);if !known{return no,false}
    p.FunctionsByName()
    found:=sourceProgramNameGet(&p.sourceProgram.functionsNames,name)
    if found.IsEmpty(){continue}
    def:=found.Get()
    formal,known:=sourceProgramFunctionFormalArgs(def);if !known{return no,false}
    assignable,known:=sourceProgramAreAssignableSeq(args,formal);if !known{return no,false}
    if !assignable{
        // Existing native failure formatter remains held.
        message:=fmt.Sprintf("Function %s with formal arguments %s cannot be applied to provided arguments %s.",name,rt.Str(def.FormalArgs()),rt.Str(args.values()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()))
    }
    same,known:=SourceTypeEqual(app.Typ(),def.Typ());if !known{return no,false}
    if !same{
        message:=fmt.Sprintf("No matching function %s found of return type %s, instead found with return type %s.",name,rt.Str(app.Typ()),rt.Str(def.Typ()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()))
    }
 }
}
func sourceProgramPredicateApplications(p *Program)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 s:=sourcewriterlist.Nil[*ConsistencyError]()
 iterator,known:=sourceProgramIterator(p);if !known{return no,false}
 for{
    n,more,known:=iterator.next();if !known{return no,false};if !more{return s,true}
    access,ok:=n.(*PredicateAccess);if !ok{continue}
    args,known:=sourceProgramPredicateAppArgs(access);if !known{return no,false}
    name:=access.PredicateName()
    p.PredicatesByName()
    found:=sourceProgramNameGet(&p.sourceProgram.predicatesNames,name)
    if found.IsEmpty(){continue}
    def:=found.Get()
    formal,_,known:=sourceProgramPredicateCallFields(def);if !known{return no,false}
    assignable,known:=sourceProgramAreAssignableSeq(args,formal);if !known{return no,false}
    if !assignable{
        message:=fmt.Sprintf("Predicate %s with formal arguments %s cannot be used with provided arguments %s.",name,rt.Str(def.FormalArgs()),rt.Str(args.values()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,access.Pos()))
    }
 }
}
func sourceProgramReadCallCheck(p *Program,function bool)[]*ConsistencyError{
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program call check owner"})}
 o:=p.sourceProgram
 cell:=&p.checkPredicateAccessesAreValid;cache:=&o.predicateApplications
 callback:=sourceProgramPredicateApplications
 if function{cell=&p.checkFunctionApplicationsAreValid;cache=&o.functionApplications;callback=sourceProgramFunctionApplications}
 result,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=callback(p);if !known{return nil,false};*cache=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(*cache,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program call check"})};return result
}
