// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala148–187 actual selected List domain applications.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
func sourceProgramDomainActualArgs(app *DomainFuncApp)(SourceDomainSeq[Exp],sourceTypeSubstitution,bool){
 var no SourceDomainSeq[Exp];var sub sourceTypeSubstitution
 if scopedSourceDomainAppMapNMarked(app){
    if !scopedSourceDomainAppMapNKnown(app){return no,sub,false}
    o:=app.sourceDomainAppMapN;return o.args,sourceTypeSubstitution{mapN:o.types},true
 }
 if scopedSourceDomainAppList1Marked(app){
    if !scopedSourceDomainAppList1Known(app){return no,sub,false}
    o:=app.sourceDomainAppList1;return SourceDomainSeqList(o.args),sourceTypeSubstitution{map1:o.types},true
 }
 if scopedSourceDomainAppVec1Marked(app){
    if !scopedSourceDomainAppVec1Known(app){return no,sub,false}
    o:=app.sourceDomainAppVec1;return SourceDomainSeqVector(o.args),sourceTypeSubstitution{map1:o.types},true
 }
 if app.sourceDomainApp!=nil{
    a,t,k:=ScopedSourceDomainAppFields(app);if !k||!a.lowerMarked{return no,sub,false}
    return SourceDomainSeqVector(a.lower),sourceTypeSubstitution{map0:t},true
 }
 return no,sub,false
}
func sourceProgramDomainFormalMap(def *DomainFunc,sub sourceTypeSubstitution)(SourceDomainSeq[*UnnamedLocalVarDecl],bool){
 var no SourceDomainSeq[*UnnamedLocalVarDecl]
 if !scopedSourceDomainFuncKnown(def)||!sub.known(){return no,false}
 o:=def.sourceDomainFunc
 callback:=func(fa AnyLocalVarDecl)(*UnnamedLocalVarDecl,bool){
    typ,known:=sourceScopedTypeSubstitute(fa.Typ(),sub);if !known{return nil,false}
    return NewUnnamedLocalVarDecl(typ,fa.Pos(),NoInfo,NoTrafos),true
 }
 if o.parsed{v,k:=sourcewriterlist.MapQualified(o.parsedArgs,func(a sourceParsedDomainFuncArg)(*UnnamedLocalVarDecl,bool){return callback(a)});return SourceDomainSeqList(v),k}
 if !o.vector{v,k:=sourcewriterlist.MapQualified(o.listArgs,func(a *LocalVarDecl)(*UnnamedLocalVarDecl,bool){return callback(a)});return SourceDomainSeqList(v),k}
 v,k:=sourcewritervec.Map(o.arguments,func(a *LocalVarDecl)(*UnnamedLocalVarDecl,bool){return callback(a)});return SourceDomainSeqVector(v),k
}
func sourceProgramDomainApplications(p *Program)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 s:=sourcewriterlist.Nil[*ConsistencyError]()
 iterator,known:=sourceProgramIterator(p);if !known{return no,false}
 for{
    node,more,known:=iterator.next();if !known{return no,false};if !more{return s,true}
    app,ok:=node.(*DomainFuncApp);if !ok{continue}
    name:=app.Funcname()
    args,sub,known:=sourceProgramDomainActualArgs(app);if !known{return no,false}
    p.DomainFunctionsByName()
    found:=sourceProgramNameGet(&p.sourceProgram.domainFunctionsNames,name)
    if found.IsEmpty(){
        message:=fmt.Sprintf("No domain function named %s found in the program.",name)
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()));continue
    }
    def:=found.Get()
    // Actual complete formalArgs.map of new unnamed typed declarations
    // before areAssignable; never reuse substituted formal type in
    // the later independent result-type demand.
    formal,known:=sourceProgramDomainFormalMap(def,sub);if !known{return no,false}
    assignable,known:=sourceProgramAreAssignableSeq(args,formal);if !known{return no,false}
    if !assignable{
        message:=fmt.Sprintf("Domain function %s with formal arguments %s cannot be applied to provided arguments %s.",name,rt.Str(def.FormalArgs()),rt.Str(args.values()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()))
    }
    lhs:=app.Typ()
    expected,known:=sourceScopedTypeSubstitute(def.Typ(),sub);if !known{return no,false}
    same,known:=SourceTypeEqual(lhs,expected);if !known{return no,false}
    if !same{
        message:=fmt.Sprintf("No matching domain function %s found of return type %s, instead found with return type %s.",name,rt.Str(app.Typ()),rt.Str(def.Typ()))
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()))
    }
    same,known=SourceCauseStringEqual(app.DomainName(),def.DomainName());if !known{return no,false}
    if !same{
        message:=fmt.Sprintf("No matching domain function %s found in domain %s, instead found in domain %s.",name,app.DomainName(),def.DomainName())
        s=sourcewriterlist.AppendOne(s,NewConsistencyError(message,app.Pos()))
    }
 }
}
func sourceProgramDomainApplicationCheck(p *Program)[]*ConsistencyError{
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program domain check owner"})}
 o:=p.sourceProgram
 result,known:=p.checkDomainFunctionApplicationsAreValid.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceProgramDomainApplications(p);if !known{return nil,false};o.domainApplications=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.domainApplications,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program domain application check"})};return result
}
