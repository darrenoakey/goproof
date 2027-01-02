// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Actual Gobra MiscTyping.scala136–139 Vector.map(miscType/typ),
// Type.scala FunctionT and InternalTupleT. Only selected actual source
// parameter map, not arbitrary native []Type or generic Vector claim.
package base

import (
    "reflect"
    "gobra-direct/viper/rt"
    ast "gobra-direct/ast/frontend"
)

type sourceFrontendTypeVectorCell struct{_ byte}
type ScopedSourceFrontendTypeVector struct{
    identity any // exact shared canonical Vector0, or fresh private cell
    values []Type
}
type sourceFrontendTypeVectorUnavailable struct{}
func(sourceFrontendTypeVectorUnavailable)Error()string{return "actual source frontend type Vector unavailable"}
func(v ScopedSourceFrontendTypeVector) known()bool{
    if len(v.values)==0{return v.identity!=nil&&v.identity==ast.SourceCanonicalVector0Reference()}
    cell,nonempty:=v.identity.(*sourceFrontendTypeVectorCell)
    if !nonempty||cell==nil{return false}
    for _,value:=range v.values{
        native:=reflect.ValueOf(value)
        if !native.IsValid()||native.Kind()!=reflect.Pointer||native.IsNil(){return false}
    }
    return true
}
// Actual source AST Vector map invokes the callback once per original
// occurrence. Canonical empty reference shared covariantly; nonempty
// result is a fresh source Vector occurrence. No native backing identity
// assertion, no construction from an unqualified Type slice.
func ScopedSourceMapParameterTypes(params ast.SourceParameterVector,typ func(ast.PParameter)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    if params.Len()==0{return ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()}}
    values:=make([]Type,params.Len())
    for i,param:=range params.Values(){values[i]=typ(param)}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
func ScopedSourceNewInternalTupleT(v ScopedSourceFrontendTypeVector)*InternalTupleT{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    result:=NewInternalTupleT(v.values)
    result.sourceVector=v
    result.sourceOwner=result
    return result
}
func ScopedSourceNewFunctionT(v ScopedSourceFrontendTypeVector,resultType Type)*FunctionT{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    result:=NewFunctionT(v.values,resultType)
    result.sourceVector=v
    result.sourceOwner=result
    return result
}
func(t *InternalTupleT) ScopedSourceTupleVector()(ScopedSourceFrontendTypeVector,bool){
    if t==nil||t.sourceOwner!=t||!t.sourceVector.known(){return ScopedSourceFrontendTypeVector{},false}
    // Native published projection is private and independently copied at
    // constructor. No arbitrary mutation API or source identity claim.
    if len(t.ts)!=len(t.sourceVector.values){return ScopedSourceFrontendTypeVector{},false}
    for i,value:=range t.ts{
        native:=reflect.ValueOf(value)
        if !native.IsValid()||native.Kind()!=reflect.Pointer||native.IsNil()||value!=t.sourceVector.values[i]{return ScopedSourceFrontendTypeVector{},false}
    }
    return t.sourceVector,true
}
func(t *FunctionT) ScopedSourceFunctionVector()(ScopedSourceFrontendTypeVector,bool){
    if t==nil||t.sourceOwner!=t||!t.sourceVector.known(){return ScopedSourceFrontendTypeVector{},false}
    if len(t.args)!=len(t.sourceVector.values){return ScopedSourceFrontendTypeVector{},false}
    for i,value:=range t.args{
        native:=reflect.ValueOf(value)
        if !native.IsValid()||native.Kind()!=reflect.Pointer||native.IsNil()||value!=t.sourceVector.values[i]{return ScopedSourceFrontendTypeVector{},false}
    }
    return t.sourceVector,true
}

// Presence is distinct from actual ownership; a copied marked Type
// must not fall into a legacy unmarked native projection.
func(t *InternalTupleT) ScopedSourceTupleVectorMarked()bool{
    return t!=nil&&(t.sourceOwner!=nil||t.sourceVector.identity!=nil)
}
func(t *FunctionT) ScopedSourceFunctionVectorMarked()bool{
    return t!=nil&&(t.sourceOwner!=nil||t.sourceVector.identity!=nil)
}
func(v ScopedSourceFrontendTypeVector) ScopedSourceSize()(int,bool){
    if !v.known(){return 0,false}
    return len(v.values),true
}
type sourceFrontendTypePair struct{left,right Type}
func(v ScopedSourceFrontendTypeVector) zip(other ScopedSourceFrontendTypeVector)([]sourceFrontendTypePair,bool){
    if !v.known()||!other.known(){return nil,false}
    n:=len(v.values)
    if len(other.values)<n{n=len(other.values)}
    result:=make([]sourceFrontendTypePair,n)
    for i:=range result{result[i]=sourceFrontendTypePair{v.values[i],other.values[i]}}
    return result,true
}
// Actual size guard precedes complete strict zip, then source forall
// callback in order. A failed comparison skips later callbacks.
func(v ScopedSourceFrontendTypeVector) ScopedSourceEqualSizeZipForall(other ScopedSourceFrontendTypeVector,check func(Type,Type)bool)(bool,bool){
    left,lk:=v.ScopedSourceSize()
    right,rk:=other.ScopedSourceSize()
    if !lk||!rk||check==nil{return false,false}
    if left!=right{return false,true}
    pairs,known:=v.zip(other)
    if !known{return false,false}
    for _,pair:=range pairs{if !check(pair.left,pair.right){return false,true}}
    return true,true
}
// Actual typeMerge tuple source: shorter strict zip, map ALL Option
// results, contains(None) after map, then map(_.get). Canonical empty
// or fresh nonempty source Vector result, never guessed native identity.
func(v ScopedSourceFrontendTypeVector) ScopedSourceZipMerge(other ScopedSourceFrontendTypeVector,merge func(Type,Type)(Type,bool))(ScopedSourceFrontendTypeVector,bool){
    pairs,known:=v.zip(other)
    if !known||merge==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    outcomes:=make([]rt.Option[Type],len(pairs))
    for i,pair:=range pairs{
        result,defined:=merge(pair.left,pair.right)
        if defined{outcomes[i]=rt.Some[Type](result)}else{outcomes[i]=rt.None[Type]()}
    }
    for _,outcome:=range outcomes{if outcome.IsEmpty(){return ScopedSourceFrontendTypeVector{},false}}
    if len(outcomes)==0{return ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()},true}
    values:=make([]Type,len(outcomes))
    for i,outcome:=range outcomes{values[i]=outcome.Get()}
    result:=ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
    if !result.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return result,true
}

// Actual PPredType(args) source Vector.map(typeSymbType), not a
// projection of arbitrary native symbol argument slices.
func ScopedSourceMapPredArgumentTypes(args ast.SourcePredTypeArgsVector,typ func(ast.PType)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    if args.Len()==0{return ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()}}
    values:=make([]Type,args.Len())
    for i,arg:=range args.Values(){values[i]=typ(arg)}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
func ScopedSourceNewPredT(v ScopedSourceFrontendTypeVector)*PredT{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    result:=NewPredT(v.values)
    result.sourceVector=v
    result.sourceOwner=result
    return result
}
func(t *PredT) ScopedSourcePredVectorMarked()bool{
    return t!=nil&&(t.sourceOwner!=nil||t.sourceVector.identity!=nil)
}
func(t *PredT) ScopedSourcePredVector()(ScopedSourceFrontendTypeVector,bool){
    if t==nil||t.sourceOwner!=t||!t.sourceVector.known()||len(t.args)!=len(t.sourceVector.values){return ScopedSourceFrontendTypeVector{},false}
    for i,value:=range t.args{
        native:=reflect.ValueOf(value)
        if !native.IsValid()||native.Kind()!=reflect.Pointer||native.IsNil()||value!=t.sourceVector.values[i]{return ScopedSourceFrontendTypeVector{},false}
    }
    return t.sourceVector,true
}
// Actual source Vector.prepended returns a fresh nonempty outer
// occurrence (including empty->singleton), retaining element order.
// No native underlying backing array/Vector subclass identity claim.
func(v ScopedSourceFrontendTypeVector) ScopedSourcePrepended(value Type)ScopedSourceFrontendTypeVector{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    native:=reflect.ValueOf(value)
    if !native.IsValid()||native.Kind()!=reflect.Pointer||native.IsNil(){panic(sourceFrontendTypeVectorUnavailable{})}
    values:=make([]Type,len(v.values)+1)
    values[0]=value
    copy(values[1:],v.values)
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}

// Actual abstract predicate constructor uses PredT(Vector()).
func ScopedSourceEmptyPredT()*PredT{
    return ScopedSourceNewPredT(ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()})
}
// Actual predicate constructor fnArgs.zip(args).collect {
// case (typ,None) => typ }. Zip finishes the shorter pair Vector
// before strict collect; Some payload is never demanded.
func(v ScopedSourceFrontendTypeVector) ScopedSourceCollectUnapplied(args ast.SourcePredArgsVector)ScopedSourceFrontendTypeVector{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    supplied:=args.Values()
    n:=len(v.values)
    if len(supplied)<n{n=len(supplied)}
    type pair struct{typ Type; arg ast.SourceAstOption[ast.PExpression]}
    pairs:=make([]pair,n)
    for i:=range pairs{pairs[i]=pair{v.values[i],supplied[i]}}
    var values []Type
    for _,p:=range pairs{
        if p.arg.IsEmpty(){values=append(values,p.typ)}
    }
    if len(values)==0{return ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()}}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}

// Original concrete Vector literal arities used by source fixed
// built-in signatures. Separate factory sites, canonical empty/fresh
// nonempty result. No exported arbitrary []Type conversion.
func ScopedSourceTypeVector0()ScopedSourceFrontendTypeVector{
    return ScopedSourceFrontendTypeVector{identity:ast.SourceCanonicalVector0Reference()}
}
func ScopedSourceTypeVector1(a Type)ScopedSourceFrontendTypeVector{
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:[]Type{a}}
}
func ScopedSourceTypeVector2(a,b Type)ScopedSourceFrontendTypeVector{
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:[]Type{a,b}}
}
func ScopedSourceTypeVector3(a,b,c Type)ScopedSourceFrontendTypeVector{
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:[]Type{a,b,c}}
}

// Actual PInvoke original args Vector map. The caller supplies only
// its real source expression type callback, not a precomputed native
// Type slice. Canonical Vector0 and fresh nonempty source occurrence.
func ScopedSourceMapInvocationTypes(args ast.SourceInvokeArgsVector,typ func(ast.PExpression)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    if args.Len()==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,args.Len())
    for i,arg:=range args.Values(){values[i]=typ(arg)}
    result:=ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
    if !result.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return result
}
// Immediate Type projection for existing exact source pattern guards;
// never used to construct/infer source Vector identity in reverse.
func(v ScopedSourceFrontendTypeVector) ScopedSourceValues()[]Type{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return append([]Type(nil),v.values...)
}

// Selected actual source Vector indexed/last/init demands used by
// Assignability's original strict multi/variadic property body.
func(v ScopedSourceFrontendTypeVector)ScopedSourceAt(i int)Type{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return v.values[i]
}
func(v ScopedSourceFrontendTypeVector)ScopedSourceInit()ScopedSourceFrontendTypeVector{
    if !v.known()||len(v.values)==0{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=len(v.values)-1
    if n==0{return ScopedSourceTypeVector0()}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:append([]Type(nil),v.values[:n]...)}
}

// Actual StmtTyping lefts.map(exprType) on the source assignee Vector,
// and lefts.map(idType) on the retained unknown-like identifier Vector.
func ScopedSourceMapAssigneeTypes(lefts ast.SourceAssigneeVector,typ func(ast.PAssignee)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=lefts.Len()
    if n==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,n)
    for i:=range values{values[i]=typ(lefts.At(i))}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
func ScopedSourceMapUnknownIdTypes(lefts ast.SourceUnkLikeIdVector,typ func(ast.PUnkLikeId)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=lefts.Len()
    if n==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,n)
    for i:=range values{values[i]=typ(lefts.At(i))}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}


// Actual select short receive Vector[PIdnUnk].map(idType), distinct
// source carrier from the wider plain/range PUnkLikeId Vector.
func ScopedSourceMapIdnUnkTypes(lefts ast.SourceIdnUnkVector,typ func(*ast.PIdnUnk)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=lefts.Len()
    if n==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,n)
    for i:=range values{values[i]=typ(lefts.At(i))}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}


// Actual ExprTyping.scala665–677 PPredConstructor FunctionT branch:
// separate zipWithIndex/filter/map for unappliedPositions and givenArgs,
// then the actual expected argument Vector zipWithIndex/filterNot/map.
// No arbitrary native index/slice input can certify the actual source args.
type ScopedSourcePredConstructorArguments struct{
    unapplied []int32
    given ast.SourceInvokeArgsVector
    ready bool
}
func ScopedSourcePredConstructorArgs(args ast.SourcePredArgsVector)ScopedSourcePredConstructorArguments{
    type pair struct{value ast.SourceAstOption[ast.PExpression];index int32}
    zip:=func()[]pair{
        n:=args.Len()
        out:=make([]pair,n)
        for i:=range out{out[i]=pair{args.At(i),int32(i)}}
        return out
    }
    first:=zip()
    var unappliedPairs []pair
    for _,item:=range first{if item.value.IsEmpty(){unappliedPairs=append(unappliedPairs,item)}}
    unapplied:=make([]int32,len(unappliedPairs))
    for i,item:=range unappliedPairs{unapplied[i]=item.index}
    hasIndex:=func(i int32)bool{
        for _,index:=range unapplied{if index==i{return true}}
        return false
    }
    second:=zip()
    var givenPairs []pair
    for _,item:=range second{if !hasIndex(item.index){givenPairs=append(givenPairs,item)}}
    given:=make([]ast.PExpression,len(givenPairs))
    for i,item:=range givenPairs{given[i]=item.value.Get()}
    return ScopedSourcePredConstructorArguments{unapplied:unapplied,given:ast.NewSourceInvokeArgsVectorFromMapped(given),ready:true}
}
func(a ScopedSourcePredConstructorArguments)Given()ast.SourceInvokeArgsVector{
    if !a.ready{panic(sourceFrontendTypeVectorUnavailable{})}
    return a.given
}
func(a ScopedSourcePredConstructorArguments)Expected(v ScopedSourceFrontendTypeVector)ScopedSourceFrontendTypeVector{
    if !a.ready||!v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    type pair struct{value Type;index int32}
    pairs:=make([]pair,len(v.values))
    for i,value:=range v.values{pairs[i]=pair{value,int32(i)}}
    var expected []pair
    for _,item:=range pairs{
        found:=false
        for _,i:=range a.unapplied{if i==item.index{found=true;break}}
        if !found{expected=append(expected,item)}
    }
    if len(expected)==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,len(expected))
    for i,item:=range expected{values[i]=item.value}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
// Original p.args.flatten for selected AbstractType branch; each Some is
// read directly from the actual Option carrier in original source order.
func ScopedSourceFlattenPredConstructorArgs(args ast.SourcePredArgsVector)ast.SourceInvokeArgsVector{
    var values []ast.PExpression
    for i:=0;i<args.Len();i++{
        value:=args.At(i)
        if !value.IsEmpty(){values=append(values,value.Get())}
    }
    return ast.NewSourceInvokeArgsVectorFromCreated(values)
}

// Scala 2.13.18 Seq.equals/sameElements with actual known-size Vector
// operands: identity first, then known sizes, then corresponding equality
// in source order. The caller retains its own selected Type case law;
// this helper does not turn unknown nested native Types into source equality.
func(v ScopedSourceFrontendTypeVector)ScopedSourceCaseVectorEquals(other ScopedSourceFrontendTypeVector,check func(Type,Type)bool)(bool,bool){
    if !v.known()||!other.known()||check==nil{return false,false}
    if v.identity==other.identity{return true,true}
    if len(v.values)!=len(other.values){return false,true}
    for i,left:=range v.values{if !check(left,other.values[i]){return false,true}}
    return true,true
}

// Actual GhostMiscTyping PMatchAdt fields.map(typ), on retained pattern
// occurrences in source order, not an already computed native Type slice.
func ScopedSourceMapMatchPatternTypes(fields ast.SourceMatchPatternVector,typ func(ast.PMatchPattern)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    if fields.Len()==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,fields.Len())
    for i,p:=range fields.Values(){values[i]=typ(p)}
    result:=ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
    if !result.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return result
}
// Actual shorter strict zip before flatMap consumer; no language
// equal-size guard in this source call.
func(v ScopedSourceFrontendTypeVector)ScopedSourceZipForEach(other ScopedSourceFrontendTypeVector,each func(Type,Type))bool{
    if each==nil{return false}
    pairs,known:=v.zip(other)
    if !known{return false}
    for _,pair:=range pairs{each(pair.left,pair.right)}
    return true
}
