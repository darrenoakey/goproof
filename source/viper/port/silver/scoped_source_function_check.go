// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Silver Function.check, Program.scala469–488,
// original region-by-region Vector flatMap/concat and conditional
// Seq results; inner existing consistency visitors remain unqualified.
package silver

import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceFunctionErrors = sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
func sourceFunctionCheckUnavailable(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function.check"})}

// Actual source Vector.flatMap calls each inner consistency function
// in order. Its existing Seq projection is consumed once; only the
// outer strict builder result is represented here.
func sourceFunctionCheckFlatMap(v sourcewritervec.SourceWriterEffectVector[Exp],f func(Exp)[]*ConsistencyError)sourceFunctionErrors{
    var result []*ConsistencyError
    for i:=0;i<v.Len();i++{result=append(result,f(v.At(i))...)}
    out,known:=sourcewritervec.BuildFrom(v,result)
    if !known{sourceFunctionCheckUnavailable()}
    return out
}
// Actual strict Vector flatMap consumes each full source List result
// before the next callback; native projection is no longer a witness.
func sourceFunctionCheckFlatMapQualified(v sourcewritervec.SourceWriterEffectVector[Exp],f func(Exp)(sourcewriterlist.List[*ConsistencyError],bool))sourceFunctionErrors{
    if !v.Known()||f==nil{sourceFunctionCheckUnavailable()}
    var values []*ConsistencyError
    for i:=0;i<v.Len();i++{
        r,k:=f(v.At(i));if !k||!r.Known(){sourceFunctionCheckUnavailable()}
        r.Each(func(e *ConsistencyError){values=append(values,e)})
    }
    out,k:=sourcewritervec.BuildFrom(v,values);if !k{sourceFunctionCheckUnavailable()};return out
}
func sourceFunctionCheckConcat(a,b sourceFunctionErrors)sourceFunctionErrors{
    out,known:=sourcewritervec.Concat(a,b)
    if !known{sourceFunctionCheckUnavailable()}
    return out
}
func sourceFunctionCheckAppend(a sourceFunctionErrors,b []*ConsistencyError)sourceFunctionErrors{
    out,known:=sourcewritervec.AppendIterableResult(a,b)
    if !known{sourceFunctionCheckUnavailable()}
    return out
}
func sourceFunctionCheckError(message string,pos Position)[]*ConsistencyError{
    // Actual selected Seq(error) singleton List, not Vector.
    return sourceTriggerListValues(sourceTriggerListCons(NewConsistencyError(message,pos),nil))
}
func sourceFunctionCheckContracts(f ScopedSourcePureFunctionFields)sourcewritervec.SourceWriterEffectVector[Exp]{
    out,known:=sourcewritervec.Concat(f.Pres,f.Posts)
    if !known{sourceFunctionCheckUnavailable()}
    return out
}
// Actual Consistency.noDuplicates(a) = a.distinct.size == a.size.
// Selected formal declaration key uses the first-list name then type
// structural law; strict mutable HashSet retains first representatives.
func sourceFunctionFormalNoDuplicates(args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl])bool{
    ops,known:=scalachamp.NewOps(
        func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)},
        func(a,b *LocalVarDecl)(bool,bool){
            if a==nil||b==nil||a.Self()!=a||b.Self()!=b{return false,false}
            if a==b{return true,true}
            same,known:=SourceCauseStringEqual(a.Name(),b.Name());if !known||!same{return same,known}
            return SourceCauseTypeEqual(a.Typ(),b.Typ(),make(map[SourceCauseTypePair]bool))
        },
        func(a,b *LocalVarDecl)(bool,bool){
            if a==nil||b==nil||a.Self()!=a||b.Self()!=b{return false,false}
            return a==b,true
        },
    )
    if !known{sourceFunctionCheckUnavailable()}
    values,known:=scalachamp.SourceStrictVectorDistinct(args.Values(),ops)
    if !known{sourceFunctionCheckUnavailable()}
    distinct,known:=sourcewritervec.BuildFrom(args,values)
    if !known{sourceFunctionCheckUnavailable()}
    return distinct.Len()==args.Len()
}
func scopedSourceFunctionCheckResult(x *Function,f ScopedSourcePureFunctionFields)sourceFunctionErrors{
    result:=sourceFunctionCheckFlatMapQualified(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
        return sourceContractNoOldError(p,"Function post-conditions must not have old expressions.")
    })
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(sourceFunctionCheckContracts(f),sourceContractNoPermForpermList))
    all:=sourceFunctionCheckContracts(f)
    // Original body.toSeq yields Nil or a singleton List, then ++.
    if f.Body.IsDefined(){
        list:=sourceTriggerListCons(f.Body.Get(),nil)
        var known bool
        all,known=sourcewritervec.AppendIterableResult(all,sourceTriggerListValues(list))
        if !known{sourceFunctionCheckUnavailable()}
    }
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(all,func(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){return sourceContractWildcardUsage(e,true)}))
    if f.Body.IsDefined(){
        ok,k:=sourceSingletonDomainSubtype(f.Body.Get().Typ(),x.typ);if !k{sourceFunctionCheckUnavailable()}
        if !ok{result=sourceFunctionCheckAppend(result,sourceFunctionCheckError("Type of function body must match function type.",x.Pos()))}
    }
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Posts,sourceContractNoPermPostList))
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Pres,sourceContractPreList))
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Posts,sourceContractPostList))
    result=sourceFunctionCheckConcat(result,sourceFunctionCheckFlatMapQualified(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
        ok,k:=sourceContractNoPermissions(p);return sourceContractError(ok,k,func()string{return "Function post-conditions must not contain permissions."},p.Pos)
    }))
    if f.Body.IsDefined(){
        r,k:=sourceContractBodyList(f.Body.Get());if !k{sourceFunctionCheckUnavailable()}
        v,k:=sourceDomainConcat(SourceDomainSeqVector(result),SourceDomainSeqList(r));if !k||!v.vector.Known(){sourceFunctionCheckUnavailable()};result=v.vector
    }
    if !sourceFunctionFormalNoDuplicates(f.Args){
        result=sourceFunctionCheckAppend(result,sourceFunctionCheckError("There must be no duplicates in formal args.",x.Pos()))
    }
    // Original final region starts immutable Seq.empty (Nil), and
    // each matched MagicWand appends one fresh singleton Seq.
    var errors *scopedSourceTriggerList[*ConsistencyError]
    for i:=0;i<f.Pres.Len();i++{
        visitor:=&sourcePredicateWandVisitor{active:make(map[Node]bool),onWand:func(m *MagicWand){
            errors=sourceTriggerListAppend(errors,NewConsistencyError("Magic wands are not supported in function's preconditions.",m.Pos()))
        }}
        if !visitor.visit(f.Pres.At(i)){sourceFunctionCheckUnavailable()}
    }
    return sourceFunctionCheckAppend(result,sourceTriggerListValues(errors))
}
// Use the original single lazy cache and retain its actual source
// Vector owner. Validate marked owner before any cached read and
// native projection correspondence after the same lazy publication.
func scopedSourcePureFunctionCheck(x *Function)[]*ConsistencyError{
    f:=scopedSourceFunctionFieldsOrPanic(x)
    actual:=x.check.Get(func()[]*ConsistencyError{
        result:=scopedSourceFunctionCheckResult(x,f)
        x.sourcePureFunction.checkResult=result
        return result.Values()
    })
    retained:=x.sourcePureFunction.checkResult
    if !retained.Known()||retained.Len()!=len(actual){sourceFunctionCheckUnavailable()}
    for i,a:=range actual{if retained.At(i)!=a{sourceFunctionCheckUnavailable()}}
    return actual
}
func ScopedSourcePureFunctionCheckVector(x *Function)(sourceFunctionErrors,bool){
    if _,known:=ScopedSourcePureFunctionFieldsOf(x);!known{return sourceFunctionErrors{},false}
    _=scopedSourcePureFunctionCheck(x)
    return x.sourcePureFunction.checkResult,true
}
