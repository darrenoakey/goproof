// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Program.scala termination-measure immutable fields, selected
// Desugar.scala4850–4889 Writer result and condition Option.
package internal
import(
    "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
)
type sourceTerminationMeasureOwner struct{
    self TerminationMeasure
    tuple SourceDesugarResultVector[Node]
    cond frontend.SourceAstOption[Expr]
}
func NewSourceTerminationMeasure(itf,hasTuple bool,tuple SourceDesugarResultVector[Node],cond frontend.SourceAstOption[Expr],info reporting.ParserInfo)TerminationMeasure{
    projected,known:=sourcePureMemberBodyProjection(cond)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    var result TerminationMeasure
    owner:=&sourceTerminationMeasureOwner{tuple:tuple,cond:cond}
    if hasTuple{
        if !tuple.known(){panic(sourceDesugarResultVectorUnavailable{})}
        if itf{x:=NewItfTupleTerminationMeasure(tuple.Values(),projected,info);x.sourceMeasure=owner;result=x}else{x:=NewNonItfTupleTerminationMeasure(tuple.Values(),projected,info);x.sourceMeasure=owner;result=x}
    }else{
        if tuple.known(){panic(sourceDesugarResultVectorUnavailable{})}
        if itf{x:=NewItfMethodWildcardMeasure(projected,info);x.sourceMeasure=owner;result=x}else{x:=NewNonItfMethodWildcardMeasure(projected,info);x.sourceMeasure=owner;result=x}
    }
    owner.self=result
    return result
}
func sourceTerminationMeasureOwnerOf(m TerminationMeasure)(*sourceTerminationMeasureOwner,[]Node,bool){
    switch x:=m.(type){
    case *ItfTupleTerminationMeasure:if x!=nil{return x.sourceMeasure,x.Tuple,true}
    case *NonItfTupleTerminationMeasure:if x!=nil{return x.sourceMeasure,x.Tuple,true}
    case *ItfMethodWildcardMeasure:if x!=nil{return x.sourceMeasure,nil,false}
    case *NonItfMethodWildcardMeasure:if x!=nil{return x.sourceMeasure,nil,false}
    }
    return nil,nil,false
}
func ScopedSourceTerminationMeasureMarked(m TerminationMeasure)bool{o,_,_:=sourceTerminationMeasureOwnerOf(m);return o!=nil}
func ScopedSourceTerminationMeasureFields(m TerminationMeasure)(SourceDesugarResultVector[Node],frontend.SourceAstOption[Expr],bool){
    var no SourceDesugarResultVector[Node]
    var noCond frontend.SourceAstOption[Expr]
    o,native,hasTuple:=sourceTerminationMeasureOwnerOf(m)
    if o==nil||o.self!=m{return no,noCond,false}
    projected,known:=sourcePureMemberBodyProjection(o.cond)
    if !known{return no,noCond,false}
    actual:=m.CondOpt()
    if projected.Defined!=actual.Defined||projected.Defined&&!sourceWriterNodeRef(projected.Value,actual.Value){return no,noCond,false}
    if hasTuple{
        if !o.tuple.known()||o.tuple.Len()!=len(native){return no,noCond,false}
        for i,e:=range native{if !sourceWriterNodeRef(o.tuple.At(i),e){return no,noCond,false}}
    }else if o.tuple.known(){return no,noCond,false}
    return o.tuple,o.cond,true
}
func sourceTerminationMeasureProduct(m TerminationMeasure,tag string)(scopedCGNodeProduct,bool){
    if !ScopedSourceTerminationMeasureMarked(m){return scopedCGNodeProduct{},false}
    tuple,cond,known:=ScopedSourceTerminationMeasureFields(m)
    if !known{return scopedCGNodeProduct{},false}
    if _,ok:=m.(TupleTerminationMeasure);ok{return scopedCGNodeProduct{tag:tag,fields:[]any{tuple,cond},kind:3},true}
    return scopedCGNodeProduct{tag:tag,fields:[]any{cond},kind:3},true
}
func recreateSourceTerminationMeasure(m TerminationMeasure,info func()reporting.ParserInfo)(Node,bool){
    tuple,cond,known:=ScopedSourceTerminationMeasureFields(m)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    _,itf:=m.(ItfMethodMeasure);_,hasTuple:=m.(TupleTerminationMeasure)
    return NewSourceTerminationMeasure(itf,hasTuple,tuple,cond,info()),true
}
