// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra DesugarWriter.scala12–14,27,43–59 and selected actual
// Desugar.scala literal and declaredExclusiveVar constructors. Source
// effect Vector observations are independent of native slice projections.
package util

import "gobra-direct/viper/deps/sourcewritervec"

// Type alias keeps the same actual erased cell across Gobra and
// Silver. No copied native projection or duplicate owner is created.
type SourceWriterEffectVector[A any] = sourcewritervec.SourceWriterEffectVector[A]
type sourceWriterEffectsUnavailable = sourcewritervec.Unavailable
func sourceWriterCanonicalKnown(canonical any)bool{return sourcewritervec.CanonicalKnown(canonical)}
func sourceWriterEffectResult[A any](canonical any,values []A)SourceWriterEffectVector[A]{return sourcewritervec.FromMappedResult(canonical,values)}
func SourceWriterEffectSame[A,B any](a SourceWriterEffectVector[A],b SourceWriterEffectVector[B])(bool,bool){return sourcewritervec.Same(a,b)}
func sourceWriterEffectConcat[A any](a,b SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){return sourcewritervec.Concat(a,b)}

type sourceWriterEffects[S,D any]struct{
    stmts SourceWriterEffectVector[S]
    decls SourceWriterEffectVector[D]
}
func sourceWriterEffectMap[S,D any](w *sourceWriterEffects[S,D])*sourceWriterEffects[S,D]{
    if w==nil{return nil}
    return &sourceWriterEffects[S,D]{stmts:w.stmts,decls:w.decls}
}
func sourceWriterEffectCombine[S,D any](a,b *sourceWriterEffects[S,D])*sourceWriterEffects[S,D]{
    if a==nil||b==nil{return nil}
    stmts,known:=sourceWriterEffectConcat(a.stmts,b.stmts);if !known{return nil}
    decls,known:=sourceWriterEffectConcat(a.decls,b.decls);if !known{return nil}
    return &sourceWriterEffects[S,D]{stmts:stmts,decls:decls}
}
// Canonical is passed only at actual scoped desugar call sites as
// ast.SourceCanonicalVector0Reference(); not inferred from a slice.
func SourceUnitWriter[S,D,R any](canonical any,res R)Writer[S,D,R]{
    stmts:=sourceWriterEffectResult[S](canonical,nil)
    decls:=sourceWriterEffectResult[D](canonical,nil)
    return Writer[S,D,R]{res:res,sourceEffects:&sourceWriterEffects[S,D]{stmts:stmts,decls:decls}}
}
// Actual declare(v) varargs singleton -> toVector; the original map
// consumer is separate and retains these two effect Vector occurrences.
func SourceDeclareWriterOne[S,D any](canonical any,value D)Writer[S,D,struct{}]{
    stmts:=sourceWriterEffectResult[S](canonical,nil)
    decls:=sourceWriterEffectResult(canonical,[]D{value})
    return Writer[S,D,struct{}]{decls:decls.Values(),res:struct{}{},sourceEffects:&sourceWriterEffects[S,D]{stmts:stmts,decls:decls}}
}
// Actual run returns a fresh Tuple3 on each selected call. Native
// Run retains its pre-existing defensive projection; no source claim
// is made for an ordinary/unqualified Writer or wider concat.
type SourceWriterRun[S,D,R any]struct{
    Statements SourceWriterEffectVector[S]
    Declarations SourceWriterEffectVector[D]
    Result R
}
func(w Writer[S,D,R])ScopedSourceRun()(*SourceWriterRun[S,D,R],bool){
    e:=w.sourceEffects
    if e==nil||!e.stmts.Known()||!e.decls.Known()||!sourcewritervec.SameCanonical(e.stmts,e.decls){return nil,false}
    return &SourceWriterRun[S,D,R]{Statements:e.stmts,Declarations:e.decls,Result:w.res},true
}

// Actual Vector.flatten uses strictOptimizedFlatten and VectorBuilder:
// full ordered addAll of each existing Vector, then result. A positive
// result owns a fresh outer Vector, even one nonempty input; the empty
// result is the original shared Vector0. Internal radix backing held.
func SourceWriterFlatten[A any](canonical any,vectors []SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){
    if !sourceWriterCanonicalKnown(canonical){return SourceWriterEffectVector[A]{},false}
    var result []A
    for _,v:=range vectors{
        if !sourcewritervec.OwnedBy(v,canonical){return SourceWriterEffectVector[A]{},false}
        result=append(result,v.Values()...)
    }
    return sourceWriterEffectResult(canonical,result),true
}
// The actual sequence Writer constructor receives already completed
// statements.flatten then declarations.flatten, not native projections.
func SourceWriterFromEffects[S,D,R any](stmts SourceWriterEffectVector[S],decls SourceWriterEffectVector[D],res R)Writer[S,D,R]{
    if !stmts.Known()||!decls.Known()||!sourcewritervec.SameCanonical(stmts,decls){panic(sourceWriterEffectsUnavailable{})}
    return Writer[S,D,R]{stmts:stmts.Values(),decls:decls.Values(),res:res,sourceEffects:&sourceWriterEffects[S,D]{stmts:stmts,decls:decls}}
}
// Actual write(x) varargs singleton -> toVector; source selected caller
// separately maps its Unit result to the final target.
func SourceWriteWriterOne[S,D any](canonical any,value S)Writer[S,D,struct{}]{
    stmts:=sourceWriterEffectResult(canonical,[]S{value})
    decls:=sourceWriterEffectResult[D](canonical,nil)
    return SourceWriterFromEffects(stmts,decls,struct{}{})
}

// Selected source first-list field reads are not Writer.run: do not
// allocate a Tuple3 or project either effect Vector. The original
// && short-circuits declaration isEmpty after nonempty statements.
func(w Writer[S,D,R])ScopedSourceEffectsEmpty()(bool,bool){
    e:=w.sourceEffects
    if e==nil||!e.stmts.Known()||!e.decls.Known()||!sourcewritervec.SameCanonical(e.stmts,e.decls){return false,false}
    return e.stmts.Len()==0&&e.decls.Len()==0,true
}
func(w Writer[S,D,R])ScopedSourceResult()(R,bool){
    e:=w.sourceEffects
    if e==nil||!e.stmts.Known()||!e.decls.Known()||!sourcewritervec.SameCanonical(e.stmts,e.decls){var zero R;return zero,false}
    return w.res,true
}

// Actual mapped result Vector uses the same source owner kind as a
// Writer effect Vector. This factory is only for actual reviewed map,
// unzip and zip result call sites, never a generic native slice claim.
func SourceWriterVectorFromMappedResult[A any](canonical any,values []A)SourceWriterEffectVector[A]{
    return sourceWriterEffectResult(canonical,values)
}
func SourceWriterVectorOwnedBy[A any](v SourceWriterEffectVector[A],canonical any)bool{
    return sourcewritervec.OwnedBy(v,canonical)
}
func SourceWriterVectorCovariantView[A,B any](v SourceWriterEffectVector[A])(SourceWriterEffectVector[B],bool){
    return sourcewritervec.CovariantView[A,B](v)
}
// Actual Vector ++ selected fitting existing Vector; original source
// identities are returned for either empty-side branch.
func SourceWriterVectorConcat[A any](a,b SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){
    return sourceWriterEffectConcat(a,b)
}

func(w Writer[S,D,R])ScopedSourceStatements()(SourceWriterEffectVector[S],bool){
    e:=w.sourceEffects
    if e==nil||!e.stmts.Known(){return SourceWriterEffectVector[S]{},false}
    return e.stmts,true
}
func(w Writer[S,D,R])ScopedSourceDeclarations()(SourceWriterEffectVector[D],bool){
    e:=w.sourceEffects
    if e==nil||!e.decls.Known(){return SourceWriterEffectVector[D]{},false}
    return e.decls,true
}
// Actual selected Vector :+ with fitting Vector0/Vector1 result.
func SourceWriterVectorAppendOne[A any](v SourceWriterEffectVector[A],value A)(SourceWriterEffectVector[A],bool){
    return sourcewritervec.AppendOne(v,value)
}
