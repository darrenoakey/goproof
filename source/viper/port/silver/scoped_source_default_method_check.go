// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Method.check Program.scala434–442: strictly ordered
// outer source Vector regions and original lazy cache. The existing
// inner Consistency visitors/native Seq results remain unqualified.
package silver

import("gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourcewriterlist")

func scopedSourceMethodCheckUnavailable(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Method.check"})}
func scopedSourceMethodCheckContracts(f ScopedSourceDefaultMethodFields)sourcewritervec.SourceWriterEffectVector[Exp]{
    out,known:=sourcewritervec.Concat(f.Pres,f.Posts);if !known{scopedSourceMethodCheckUnavailable()}
    return out
}
func scopedSourceMethodCheckResult(x *Method,f ScopedSourceDefaultMethodFields)sourceFunctionErrors{
    result:=sourceFunctionCheckFlatMapQualified(f.Pres,sourceContractPreList)
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Posts,sourceContractPostList))
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
        return sourceContractNoClassError(p,func(n Node)bool{_,ok:=n.(*Result);return ok},"Method postconditions must have no result variables.")
    }))
    // Actual body.fold(Seq.empty) by-name None or one Some callback.
    if f.Body.IsDefined(){
        r,k:=sourceMethodNoArgsReassigned(SourceDomainSeqVector(f.Args),f.Body.Get());if !k{scopedSourceMethodCheckUnavailable()}
        mapped,k:=sourceDomainConcat(SourceDomainSeqVector(result),SourceDomainSeqList(r));if !k||!mapped.vector.Known(){scopedSourceMethodCheckUnavailable()};result=mapped.vector
    }
    args,known:=sourcewritervec.Concat(f.Args,f.Returns)
    if !known{scopedSourceMethodCheckUnavailable()}
    concrete:=true
    for i:=0;i<args.Len();i++{
        if !args.At(i).Typ().IsConcrete(){concrete=false;break}
    }
    if !concrete{result=sourceFunctionCheckAppend(result,sourceFunctionCheckError("Formal args and returns must have concrete types.",x.Pos()))}
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(scopedSourceMethodCheckContracts(f),sourceContractNoPermForpermList))
    // The actual independently cached source List is consumed once.
    returnCheck,k:=sourceDomainConcat(SourceDomainSeqVector(result),SourceDomainSeqList(scopedSourceMethodReturnCheck(x,f)));if !k||!returnCheck.vector.Known(){scopedSourceMethodCheckUnavailable()};result=returnCheck.vector
    // An independent source pres++posts then body.toSeq (Nil or
    // singleton List) before wildcard checks, widened without map.
    all,known:=sourcewritervec.CovariantView[Exp,Node](scopedSourceMethodCheckContracts(f))
    if !known{scopedSourceMethodCheckUnavailable()}
    if f.Body.IsDefined(){
        all,known=sourcewritervec.AppendIterableResult(all,sourceTriggerListValues(sourceTriggerListCons[Node](f.Body.Get(),nil)))
        if !known{scopedSourceMethodCheckUnavailable()}
    }
    var errors []*ConsistencyError
    for i:=0;i<all.Len();i++{
        r,k:=sourceContractWildcardUsage(all.At(i),false);if !k{scopedSourceMethodCheckUnavailable()}
        r.Each(func(e *ConsistencyError){errors=append(errors,e)})
    }
    suffix,known:=sourcewritervec.BuildFrom(all,errors)
    if !known{scopedSourceMethodCheckUnavailable()}
    return sourceFunctionCheckConcat(result,suffix)
}
func scopedSourceDefaultMethodCheck(x *Method)[]*ConsistencyError{
    f,known:=ScopedSourceDefaultMethodFieldsOf(x)
    if !known{scopedSourceMethodCheckUnavailable()}
    actual:=x.check.Get(func()[]*ConsistencyError{
        result:=scopedSourceMethodCheckResult(x,f)
        x.sourceDefaultMethod.checkResult=result
        return result.Values()
    })
    retained:=x.sourceDefaultMethod.checkResult
    if !retained.Known()||retained.Len()!=len(actual){scopedSourceMethodCheckUnavailable()}
    for i,v:=range actual{if retained.At(i)!=v{scopedSourceMethodCheckUnavailable()}}
    return actual
}
func ScopedSourceDefaultMethodCheckVector(x *Method)(sourceFunctionErrors,bool){
    if _,known:=ScopedSourceDefaultMethodFieldsOf(x);!known{return sourceFunctionErrors{},false}
    _=scopedSourceDefaultMethodCheck(x)
    return x.sourceDefaultMethod.checkResult,true
}
