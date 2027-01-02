// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala155–160 actual generated Seqn lazy scopedDecls.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceGeneratedSeqnScopeMarked(x *Seqn)bool{return x!=nil&&(x.sourceDefaultMethodSeqn!=nil||ScopedSourceOutlineGeneratedLowerMarked(x)||ScopedSourceMethodBackAssignmentsMarked(x))}
func sourceGeneratedSeqnScopeFields(x *Seqn)(sourcewritervec.SourceWriterEffectVector[Stmt],SourceDomainSeq[Declaration],bool){
 var ns sourcewritervec.SourceWriterEffectVector[Stmt]
 var nd SourceDomainSeq[Declaration]
 if !sourceGeneratedSeqnScopeMarked(x)||x.Self()!=x{return ns,nd,false}
 if x.sourceDefaultMethodSeqn!=nil{
    o:=x.sourceDefaultMethodSeqn
    switch o.site{
    case scopedSourceDefaultMethodInit:if !ScopedSourceDefaultMethodInitAdmitted(x){return ns,nd,false}
    case scopedSourceDefaultMethodBody:if !ScopedSourceDefaultMethodBodyAdmitted(x){return ns,nd,false}
    case scopedSourceDefaultMethodAssumeFalse:if !scopedSourceMethodAssumeFalseBodyAdmitted(x){return ns,nd,false}
    default:return ns,nd,false
    }
    return o.statements,SourceDomainSeqVector(o.declarations),true
 }
 if ScopedSourceOutlineGeneratedLowerMarked(x){
    s,d,k:=ScopedSourceOutlineGeneratedLowerFields(x);if !k{return ns,nd,false}
    ds,k:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](d);return s,SourceDomainSeqVector(ds),k
 }
 s,k:=ScopedSourceMethodBackAssignments(x);if !k{return ns,nd,false}
 return s,SourceDomainSeqList(sourcewriterlist.Nil[Declaration]()),true
}
func sourceGeneratedSeqnScopedDecls(x *Seqn)(SourceDomainSeq[Declaration],bool){
 var no SourceDomainSeq[Declaration]
 statements,declarations,k:=sourceGeneratedSeqnScopeFields(x);if !k{return no,false}
 _,known:=x.scopedDecls.GetQualified(func()([]Declaration,bool){
    // Original strict ss.flatMap, completing each actual callback.
    // Selected non-extension returns canonical Nil; arbitrary extension
    // declaration producers remain technical.
    var values []Declaration
    for i:=0;i<statements.Len();i++{
       l,v,k:=sourceParsedSeqnExtensionDeclarations(statements.At(i));if !k||!l.Known()||v.Known(){return nil,false}
       l.Each(func(d Declaration){values=append(values,d)})
    }
    extension,k:=sourcewritervec.BuildFrom(statements,values);if !k{return nil,false}
    result,k:=sourceDomainConcat(declarations,SourceDomainSeqVector(extension));if !k{return nil,false}
    x.sourceGeneratedSeqnScope=result;return result.values(),true
 },func(v []Declaration)bool{return x.sourceGeneratedSeqnScope.matches(v)})
 return x.sourceGeneratedSeqnScope,known
}
