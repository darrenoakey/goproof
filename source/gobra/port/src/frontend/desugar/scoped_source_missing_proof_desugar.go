// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Desugar.scala3564–3578 actual source map over retained missing
// Tuple4 Vector. Parameter vectors stay retained through source callbacks;
// final subtype proof constructor native projection is a separate boundary.
package desugar
import(
    "fmt"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/reporting"
    "gobra-direct/theory"
    "gobra-direct/viper/rt"
)
func(d *desugarer)sourceMissingImplProofs()in.SourceDesugarResultVector[in.Member]{
    a:=d.scopedAttribution
    input:=a.owner(d.info).ScopedSourceMissingImplProofsIn(a.scope)
    var members []in.Member
    for i:=0;i<input.Len();i++{
        missing:=input.At(i)
        implT,itfT,implSymb,itfSymb:=missing.Typ,missing.Itf,missing.Impl,missing.Spec
        subProxy:=d.methodProxyFromSymb(implSymb)
        superT,ok:=d.interfaceType(d.typeD(itfT,theory.Exclusive,reporting.ParserUnsourcedSingleton))
        if !ok{panic(rt.NewNoSuchElementException("None.get"))}
        superProxy:=d.methodProxyFromSymb(itfSymb)
        receiver:=d.sourceReceiverD(implSymb.Decl.Receiver,contextInfo(implSymb.Context()).GetTypeInfo()).par
        argIndices:=sourceParameterIndexVector(implSymb.ScopedSourceArgsVector())
        args:=make([]*in.ParameterIn,argIndices.Len())
        for j:=range args{
            pair:=argIndices.At(j)
            args[j]=d.sourceInParameterD(pair.param,pair.index,contextInfo(implSymb.Context()).GetTypeInfo()).par
        }
        argVector:=in.NewSourceDesugarResultVectorFromMappedResult(args)
        resultIndices:=sourceParameterIndexVector(implSymb.Result().Outs)
        results:=make([]*in.ParameterOut,resultIndices.Len())
        for j:=range results{
            pair:=resultIndices.At(j)
            results[j]=d.sourceOutParameterD(pair.param,pair.index,contextInfo(implSymb.Context()).GetTypeInfo()).par
        }
        resultVector:=in.NewSourceDesugarResultVectorFromMappedResult(results)
        src:=d.meta(implSymb.Decl,contextInfo(implSymb.Context()).GetTypeInfo()).CreateAnnotatedInfo(
            reporting.AutoImplProofAnnotation{SubT:fmt.Sprint(implT),SuperT:itfT.String()})
        if itfSymb.IsPure(){
            members=append(members,in.NewPureMethodSubtypeProof(subProxy,superT,superProxy,receiver,argVector.Values(),resultVector.Values(),in.ExprOpt{},src))
        }else{
            members=append(members,in.NewMethodSubtypeProof(subProxy,superT,superProxy,receiver,argVector.Values(),resultVector.Values(),nil,src))
        }
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(members)
}
