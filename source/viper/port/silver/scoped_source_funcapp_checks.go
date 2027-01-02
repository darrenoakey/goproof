// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Expression.scala398,413: original lazy args.flatMap(checkPure).
package silver

func sourceAppCheckProjection(actual []*ConsistencyError,v sourceFunctionErrors)[]*ConsistencyError{
    if !v.Known()||v.Len()!=len(actual){panic(SourceAnnotationInfoUnavailable{Stage:"actual source function application check cache"})}
    for i,e:=range actual{if v.At(i)!=e{panic(SourceAnnotationInfoUnavailable{Stage:"actual source function application check projection"})}}
    return actual
}
func scopedSourceFuncAppCheck(x *FuncApp,args ScopedSourceFuncAppVector)[]*ConsistencyError{
    // Actual retained Vector and source inner List.
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        result,k:=sourceApplicationPureVector(args.lower);if !k{return nil,false}
        x.sourceCallCheck=result
        return result.Values(),true
    },func(v []*ConsistencyError)bool{return SourceDomainSeqVector(x.sourceCallCheck).matches(v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source function application check owner"})}
    return actual
}
func ScopedSourceFuncAppCheckVector(x *FuncApp)(sourceFunctionErrors,bool){
    args,known:=ScopedSourceFuncAppArgs(x)
    if !known||!args.lowerMarked{return sourceFunctionErrors{},false}
    _=scopedSourceFuncAppCheck(x,args)
    return x.sourceCallCheck,true
}
func scopedSourceDomainFuncAppCheck(x *DomainFuncApp)[]*ConsistencyError{
 if sourceTerminationListMapAppMarked(x){return sourceTerminationListMapAppCheck(x)}
    if scopedSourceDomainAppMapNMarked(x){return sourceDomainAppMapNCheck(x)}
    if scopedSourceDomainAppVec1Marked(x){return sourceDomainAppVec1Check(x)}
    if scopedSourceDomainAppList1Marked(x){return sourceDomainAppList1Check(x)}
    args,_,known:=ScopedSourceDomainAppFields(x)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFuncApp.check owner"})}
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        result,k:=sourceApplicationPureVector(args.lower);if !k{return nil,false}
        x.sourceDomainApp.checkResult=result
        return result.Values(),true
    },func(v []*ConsistencyError)bool{return SourceDomainSeqVector(x.sourceDomainApp.checkResult).matches(v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source domain application check owner"})}
    return actual
}
func ScopedSourceDomainFuncAppCheckVector(x *DomainFuncApp)(sourceFunctionErrors,bool){
    if _,_,known:=ScopedSourceDomainAppFields(x);!known{return sourceFunctionErrors{},false}
    _=scopedSourceDomainFuncAppCheck(x)
    return x.sourceDomainApp.checkResult,true
}
