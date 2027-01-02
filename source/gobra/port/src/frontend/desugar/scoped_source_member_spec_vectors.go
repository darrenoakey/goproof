// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual impure Function/Closure/Method source pres/posts/termination
// and backend annotation vectors, Desugar.scala590–593,673–675,
// 725–726,870–876,924–925.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)
func(d *desugarer)sourceSpecificationsD(ctx *functionContext,ti info.TypeInfo,asserts util.SourceWriterEffectVector[ast.PExpression])in.SourceDesugarResultVector[in.Assertion]{
    source:=in.NewSourceDesugarResultVectorFromEffects(asserts)
    mapped:=make([]in.Assertion,source.Len())
    for i:=range mapped{mapped[i]=d.specificationD(ctx,ti,source.At(i))}
    return in.NewSourceDesugarResultVectorFromMappedResult(mapped)
}
func(d *desugarer)sourceTerminationMeasuresD(ctx *functionContext,ti info.TypeInfo,measures ast.SourceFunctionSpecMeasuresVector)in.SourceDesugarResultVector[in.TerminationMeasure]{
    // Original complete measures.map(terminationMeasureD) then sequence
    // and direct .res. Existing selected sequence keeps actual result Vec.
    mapped:=make([]w[in.TerminationMeasure],measures.Len())
    for i:=range mapped{mapped[i]=d.terminationMeasureD(ctx,ti,false,measures.At(i))}
    result:=resultOf(sourceLiteralDSequence(sourceLiteralDVectorFromMap(mapped)))
    return result.source
}
func(d *desugarer)sourceBackendAnnotations(annotations ast.SourceFunctionSpecAnnotationsVector)in.SourceDesugarResultVector[*util.BackendAnnotation]{
    mapped:=make([]*util.BackendAnnotation,annotations.Len())
    for i:=range mapped{
        value:=annotations.At(i)
        key,values:=value.Key,value.Values
        annotation,known:=util.NewScopedSourceBackendAnnotation(key,values)
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual member BackendAnnotation values Vector"})}
        mapped[i]=annotation
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(mapped)
}
