// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// TypeEncoding.scala58–67 actual Vector(_) and original constant/builtin
// member unit(Vector.empty) sites. No receipt inferred from native result.
package util
import(
    "reflect"
    internal "gobra-direct/ast/ast_internal"
    ast "gobra-direct/viper/silver"
    gobrautil "gobra-direct/util"
)
type sourceMemberVectorReceipt struct{vector internal.SourceDesugarResultVector[ast.Member]}
func ScopedSourceMemberWriterContext(ctx any)bool{return sourceWriterCausedBy(ctx)}
func SourceMemberVectorMap[A any](w MemberWriter[A],f func(A)internal.SourceDesugarResultVector[ast.Member])MemberWriter[[]ast.Member]{
    v:=f(w.Res)
    return MemberWriter[[]ast.Member]{Sum:w.Sum,Res:v.Values(),sourceMemberVector:&sourceMemberVectorReceipt{vector:v}}
}
func SourceMemberSingletonWriter[A ast.Member](w MemberWriter[A])MemberWriter[[]ast.Member]{
    return SourceMemberVectorMap(w,func(x A)internal.SourceDesugarResultVector[ast.Member]{
        return internal.NewSourceDesugarResultVectorFromMappedResult([]ast.Member{x})
    })
}
func SourceMemberVectorUnit(v internal.SourceDesugarResultVector[ast.Member])MemberWriter[[]ast.Member]{
    return MemberWriter[[]ast.Member]{Sum:EmptyContainer[MemberKind](),Res:v.Values(),sourceMemberVector:&sourceMemberVectorReceipt{vector:v}}
}
func SourceMemberEmptyWriter()MemberWriter[[]ast.Member]{
    return SourceMemberVectorUnit(internal.NewSourceDesugarResultVectorFromMappedResult[ast.Member](nil))
}
func ScopedSourceMemberWriterResult(w MemberWriter[[]ast.Member])(internal.SourceDesugarResultVector[ast.Member],bool){
    var no internal.SourceDesugarResultVector[ast.Member]
    r:=w.sourceMemberVector
    if r==nil||r.vector.Len()!=len(w.Res){return no,false}
    for i,x:=range w.Res{
        a,b:=reflect.ValueOf(r.vector.At(i)),reflect.ValueOf(x)
        if !a.IsValid()||!b.IsValid()||a.Type()!=b.Type()||a.Kind()!=reflect.Pointer||a.IsNil()||b.IsNil()||a.Pointer()!=b.Pointer(){return no,false}
    }
    return r.vector,true
}

// Original GlobalVarDeclaration returns Vector[Function], and
// TypeEncoding.member case g(r) returns the identical covariant
// Writer result Vector[Member] without any source map/allocation.
func SourceGlobalFunctionsUnit(v internal.SourceDesugarResultVector[*ast.Function])MemberWriter[[]*ast.Function]{
    widened,known:=gobrautil.SourceWriterVectorCovariantView[*ast.Function,ast.Member](v.SourceEffects())
    if !known{panic(internal.ScopedLookupTableUnavailable{Stage:"source global Function Vector covariance"})}
    return MemberWriter[[]*ast.Function]{Sum:EmptyContainer[MemberKind](),Res:v.Values(),sourceMemberVector:&sourceMemberVectorReceipt{vector:internal.NewSourceDesugarResultVectorFromEffects(widened)}}
}
func SourceWidenGlobalFunctionsWriter(w MemberWriter[[]*ast.Function])MemberWriter[[]ast.Member]{
    r:=w.sourceMemberVector
    if r==nil||r.vector.Len()!=len(w.Res){panic(internal.ScopedLookupTableUnavailable{Stage:"actual global Function Writer Vector"})}
    for i,x:=range w.Res{if x==nil||r.vector.At(i)!=ast.Member(x){panic(internal.ScopedLookupTableUnavailable{Stage:"actual global Function Writer occurrence"})}}
    return MemberWriter[[]ast.Member]{Sum:w.Sum,Res:r.vector.Values(),sourceMemberVector:r}
}
