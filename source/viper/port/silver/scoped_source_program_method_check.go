// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Program.scala55–72 actual methods.flatMap, body Option
// and separate returns/args assignment checks on retained source Lists.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
func sourceProgramMethodCallsIn(p *Program,m *Method)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 s:=sourcewriterlist.Nil[*ConsistencyError]()
 o,known:=sourceProgramMethodCallFields(m);if !known{return no,false}
 if o.body.IsEmpty(){return s,true}
 iterator,known:=sourceProgramIterator(o.body.Get());if !known{return no,false}
 for{
    n,more,known:=iterator.next();if !known{return no,false};if !more{return s,true}
    call,ok:=n.(*MethodCall);if !ok{continue}
    name:=call.MethodName()
    args,targets,known:=sourceProgramMethodActualFields(call);if !known{return no,false}
    p.MethodsByName()
    found:=sourceProgramNameGet(&p.sourceProgram.methodsNames,name)
    if found.IsEmpty(){continue}
    def:=found.Get()
    method,known:=sourceProgramMethodCallFields(def);if !known{return no,false}
    assignable,known:=sourceProgramAreAssignableSeq(method.returns,targets);if !known{return no,false}
    if !assignable{
        message:=fmt.Sprintf("Formal returns %s of method %s are not assignable to targets %s.",rt.Str(def.FormalReturns()),name,rt.Str(targets.values()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,call.Pos()))
    }
    assignable,known=sourceProgramAreAssignableSeq(args,method.args);if !known{return no,false}
    if !assignable{
        message:=fmt.Sprintf("Arguments %s are not assignable to formal arguments %s of method %s.",rt.Str(args.values()),rt.Str(def.FormalArgs()),name)
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,call.Pos()))
    }
 }
}
func sourceProgramMethodCalls(p *Program)[]*ConsistencyError{
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program method calls owner"})}
 o:=p.sourceProgram
 result,known:=p.checkMethodCallsAreValid.GetQualified(func()([]*ConsistencyError,bool){
    errors,known:=sourcewriterlist.FlatMapSeq(fields.Methods,func(m *Method)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
        v,known:=sourceProgramMethodCallsIn(p,m);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},known
    })
    if !known{return nil,false};o.methodApplications=errors;return errors.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.methodApplications,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program method calls"})};return result
}
