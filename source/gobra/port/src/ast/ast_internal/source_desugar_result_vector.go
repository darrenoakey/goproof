// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected Gobra DesugarWriter.scala and Desugar.scala literal results.
// Relocates the already reviewed actual source Vector occurrence into
// its downstream constructor package. NewSource..FromMappedResult is
// used only on the actual selected map/unzip/zip result producers;
// native slices without that source call-site evidence are not admitted.
package internal

import(
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/util"
)

// Same actual immutable Vector owner as DesugarWriter effects. The
// wrapper does not allocate another source object or infer one from a
// projection. Cross-package typed views preserve the original identity.
type SourceDesugarResultVector[A any]struct{
    source util.SourceWriterEffectVector[A]
}
type sourceDesugarResultVectorUnavailable struct{}
func(sourceDesugarResultVectorUnavailable)Error()string{return "actual source Desugar result Vector unavailable"}
func NewSourceDesugarResultVectorFromMappedResult[A any](values []A)SourceDesugarResultVector[A]{
    return SourceDesugarResultVector[A]{source:util.SourceWriterVectorFromMappedResult(frontend.SourceCanonicalVector0Reference(),values)}
}
func NewSourceDesugarResultVectorFromEffects[A any](source util.SourceWriterEffectVector[A])SourceDesugarResultVector[A]{
    v:=SourceDesugarResultVector[A]{source:source}
    if !v.known(){panic(sourceDesugarResultVectorUnavailable{})}
    return v
}
func(v SourceDesugarResultVector[A])SourceEffects()util.SourceWriterEffectVector[A]{
    if !v.known(){panic(sourceDesugarResultVectorUnavailable{})}
    return v.source
}
func(v SourceDesugarResultVector[A])known()bool{
    return util.SourceWriterVectorOwnedBy(v.source,frontend.SourceCanonicalVector0Reference())
}
func(v SourceDesugarResultVector[A])retainedValues()[]A{
    if !v.known(){panic(sourceDesugarResultVectorUnavailable{})}
    // Native read-only traversal projection; actual lower cell remains
    // authoritative and its element references are retained unchanged.
    return v.source.Values()
}
// Defensive native projection, not the source object's identity.
func(v SourceDesugarResultVector[A])Values()[]A{return v.retainedValues()}
func(v SourceDesugarResultVector[A])Len()int{
    if !v.known(){panic(sourceDesugarResultVectorUnavailable{})}
    return v.source.Len()
}
func(v SourceDesugarResultVector[A])At(i int)A{
    if !v.known(){panic(sourceDesugarResultVectorUnavailable{})}
    return v.source.At(i)
}
func SourceDesugarResultVectorSame[A,B any](a SourceDesugarResultVector[A],b SourceDesugarResultVector[B])(bool,bool){
    if !a.known()||!b.known(){return false,false}
    return util.SourceWriterEffectSame(a.source,b.source)
}

// Actual selected CGEdges m.args: Vector[Parameter.In] passed to
// MethodCall(..., args: Vector[Expr]) by source covariance. No new
// Vector or rebuilt expression list is produced at this boundary.
func WidenSourceParameterInExprVector(v SourceDesugarResultVector[*ParameterIn])(SourceDesugarResultVector[Expr],bool){
    if !v.known(){return SourceDesugarResultVector[Expr]{},false}
    widened,known:=util.SourceWriterVectorCovariantView[*ParameterIn,Expr](v.source)
    if !known{return SourceDesugarResultVector[Expr]{},false}
    return NewSourceDesugarResultVectorFromEffects(widened),true
}
