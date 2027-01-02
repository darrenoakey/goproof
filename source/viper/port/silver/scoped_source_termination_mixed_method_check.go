// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala434–452 Method actual mixed receiver Check.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationSeqErrors[A any](v SourceDomainSeq[A],f func(A)(sourcewriterlist.List[*ConsistencyError],bool))(SourceDomainSeq[*ConsistencyError],bool){
 var no SourceDomainSeq[*ConsistencyError];if !v.known()||f==nil{return no,false}
 if v.list.Known(){
   result,k:=sourcewriterlist.FlatMapSeq(v.list,func(a A)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){r,k:=f(a);return r,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k})
   return SourceDomainSeqList(result),k
 }
 var values []*ConsistencyError
 for i:=0;i<v.vector.Len();i++{
    r,k:=f(v.vector.At(i));if !k||!r.Known(){return no,false}
    r.Each(func(e *ConsistencyError){values=append(values,e)})
 }
 result,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(result),k
}
func sourceTerminationMixedMethodReturnCheck(x *Method)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 o,k:=sourceTerminationMethodFields(x);if !k{return no,false};f:=o.fields
 _,k=x.checkReturnsNotUsedInPreconditions.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceMethodReturnCheckFrom(f.pres,f.returns);if !k{return nil,false}
    o.returnCheck=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.returnCheck,v)})
 if !k{return no,false};return o.returnCheck,true
}
func sourceTerminationMixedMethodCheck(x *Method)(SourceDomainSeq[*ConsistencyError],bool){
 var no SourceDomainSeq[*ConsistencyError]
 o,k:=sourceTerminationMethodFields(x);if !k{return no,false};f:=o.fields
 _,k=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceTerminationSeqErrors(f.pres,sourceContractPreList);if !k{return nil,false}
    post,k:=sourceTerminationSeqErrors(f.posts,sourceContractPostList);if !k{return nil,false}
    result,k=sourceDomainConcat(result,post);if !k{return nil,false}
    noResult,k:=sourceTerminationSeqErrors(f.posts,func(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
       return sourceContractNoClassError(e,func(n Node)bool{_,k:=n.(*Result);return k},"Method postconditions must have no result variables.")
    });if !k{return nil,false}
    result,k=sourceDomainConcat(result,noResult);if !k{return nil,false}
    // Actual body Some callback, original formalArgs receiver.
    bodyErrors,k:=sourceMethodNoArgsReassigned(f.args,f.body.Get());if !k{return nil,false}
    result,k=sourceDomainConcat(result,SourceDomainSeqList(bodyErrors));if !k{return nil,false}
    decls,k:=sourceDomainConcat(f.args,f.returns);if !k{return nil,false}
    typeErrors:=sourcewriterlist.Nil[*ConsistencyError]()
    if !sourceLibrarySeqForall(decls,func(d *LocalVarDecl)bool{return d.Typ().IsConcrete()}){
        typeErrors=sourcewriterlist.Literal(NewConsistencyError("Formal args and returns must have concrete types.",x.Pos()))
    }
    result,k=sourceDomainConcat(result,SourceDomainSeqList(typeErrors));if !k{return nil,false}
    contracts,k:=sourceDomainConcat(f.pres,f.posts);if !k{return nil,false}
    perms,k:=sourceTerminationSeqErrors(contracts,sourceContractNoPermForpermList);if !k{return nil,false}
    result,k=sourceDomainConcat(result,perms);if !k{return nil,false}
    rets,k:=sourceTerminationMixedMethodReturnCheck(x);if !k{return nil,false}
    result,k=sourceDomainConcat(result,SourceDomainSeqList(rets));if !k{return nil,false}
    // Independent original pres ++ posts before fresh body.toSeq.
    contracts,k=sourceDomainConcat(f.pres,f.posts);if !k{return nil,false}
    all,k:=sourceDomainCovariant[Exp,Node](contracts);if !k{return nil,false}
    all,k=sourceDomainConcat(all,SourceDomainSeqList(sourcewriterlist.Literal[Node](f.body.Get())));if !k{return nil,false}
    wild,k:=sourceTerminationSeqErrors(all,func(n Node)(sourcewriterlist.List[*ConsistencyError],bool){return sourceContractWildcardUsage(n,false)});if !k{return nil,false}
    result,k=sourceDomainConcat(result,wild);if !k{return nil,false}
    o.check=result;return result.values(),true
 },func(v []*ConsistencyError)bool{return o.check.matches(v)})
 if !k{return no,false};return o.check,true
}
