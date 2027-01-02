// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Source.scala25–75 and Viper Position.scala48,92–99,
// Common.scala25–38. Actual source permission metadata value domain.
// No generic reflective identity/equality or path spelling fallback.
package reporting

import (
    "hash/maphash"
    "unicode/utf8"
    "gobra-direct/ast/frontend"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

func scopedSourceMetadataStringEqual(a,b string)(bool,bool){
    if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
    return a==b,true
}

// Source annotations include actual native value and pointer carriers.
// Only ordinary OverwriteErrorAnnotation is not a case class/object:
// no function pointer, error function equality or value hash stands in
// for its source object identity.
type scopedSourceAnnotationValue struct{tag string; fields []string}
func scopedSourceAnnotationShape(a Annotation)(scopedSourceAnnotationValue,bool){
    switch x:=a.(type){
    case OverflowCheckAnnotation:return scopedSourceAnnotationValue{tag:"OverflowCheckAnnotation"},true
    case *OverflowCheckAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"OverflowCheckAnnotation"},true}
    case ReceiverNotNilCheckAnnotation:return scopedSourceAnnotationValue{tag:"ReceiverNotNilCheckAnnotation"},true
    case *ReceiverNotNilCheckAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"ReceiverNotNilCheckAnnotation"},true}
    case ImportPreNotEstablished:return scopedSourceAnnotationValue{tag:"ImportPreNotEstablished"},true
    case *ImportPreNotEstablished:if x!=nil{return scopedSourceAnnotationValue{tag:"ImportPreNotEstablished"},true}
    case MainPreNotEstablished:return scopedSourceAnnotationValue{tag:"MainPreNotEstablished"},true
    case *MainPreNotEstablished:if x!=nil{return scopedSourceAnnotationValue{tag:"MainPreNotEstablished"},true}
    case LoopInvariantNotEstablishedAnnotation:return scopedSourceAnnotationValue{tag:"LoopInvariantNotEstablishedAnnotation"},true
    case *LoopInvariantNotEstablishedAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"LoopInvariantNotEstablishedAnnotation"},true}
    case NoPermissionToRangeExpressionAnnotation:return scopedSourceAnnotationValue{tag:"NoPermissionToRangeExpressionAnnotation"},true
    case *NoPermissionToRangeExpressionAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"NoPermissionToRangeExpressionAnnotation"},true}
    case InsufficientPermissionToRangeExpressionAnnotation:return scopedSourceAnnotationValue{tag:"InsufficientPermissionToRangeExpressionAnnotation"},true
    case *InsufficientPermissionToRangeExpressionAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"InsufficientPermissionToRangeExpressionAnnotation"},true}
    case InvalidImplTermMeasureAnnotation:return scopedSourceAnnotationValue{tag:"InvalidImplTermMeasureAnnotation"},true
    case *InvalidImplTermMeasureAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"InvalidImplTermMeasureAnnotation"},true}
    case IsInvariantAnnotation:return scopedSourceAnnotationValue{tag:"IsInvariantAnnotation"},true
    case *IsInvariantAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"IsInvariantAnnotation"},true}
    case InvariantMightBeOpenAnnotation:return scopedSourceAnnotationValue{tag:"InvariantMightBeOpenAnnotation"},true
    case *InvariantMightBeOpenAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"InvariantMightBeOpenAnnotation"},true}
    case InvariantNotRestoredAnnotation:return scopedSourceAnnotationValue{tag:"InvariantNotRestoredAnnotation"},true
    case *InvariantNotRestoredAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"InvariantNotRestoredAnnotation"},true}
    case AutoImplProofAnnotation:return scopedSourceAnnotationValue{tag:"AutoImplProofAnnotation",fields:[]string{x.SubT,x.SuperT}},true
    case *AutoImplProofAnnotation:if x!=nil{return scopedSourceAnnotationValue{tag:"AutoImplProofAnnotation",fields:[]string{x.SubT,x.SuperT}},true}
    }
    return scopedSourceAnnotationValue{},false
}
func ScopedSourceAnnotationEqual(a,b Annotation)(bool,bool){
    x,ok:=scopedSourceAnnotationShape(a);if !ok{return false,false}
    y,ok:=scopedSourceAnnotationShape(b);if !ok{return false,false}
    if x.tag!=y.tag{return false,true}
    for i,f:=range x.fields{
        same,known:=scopedSourceMetadataStringEqual(f,y.fields[i])
        if !known||!same{return same,known}
    }
    return true,true
}
func ScopedSourceAnnotationHash(a Annotation)(uint32,bool){
    x,known:=scopedSourceAnnotationShape(a);if !known{return 0,false}
    hashes:=make([]uint32,0,len(x.fields))
    for _,f:=range x.fields{
        h,ok:=util.ScalaUTF16StringHash(f);if !ok{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(x.tag,hashes...)
}

// PositionManager.Translate and SourcePosition.apply(file,line,column)
// actually construct LineColumnPosition, not arbitrary HasLineColumn.
func scopedSourceLineColumnEqual(a,b vpr.HasLineColumn)(bool,bool){
    x,ok:=a.(*vpr.LineColumnPosition);if !ok||x==nil{return false,false}
    y,ok:=b.(*vpr.LineColumnPosition);if !ok||y==nil{return false,false}
    if x==y{return true,true}
    xl,yl:=x.Line(),y.Line()
    if int(int32(xl))!=xl||int(int32(yl))!=yl{return false,false}
    if xl!=yl{return false,true}
    xc,yc:=x.Column(),y.Column()
    if int(int32(xc))!=xc||int(int32(yc))!=yc{return false,false}
    return xc==yc,true
}

// SourcePosition.equalityDefiningMembers: file, start, end.
// End is actual Option[LineColumnPosition] structural value, not an
// inferred tuple or source occurrence reference. Hash initialization
// remains a separate source-construction prerequisite.
func ScopedSourcePositionEqual(a,b *vpr.SourcePosition)(bool,bool){
    if a==nil||b==nil{return a==b,true}
    if a==b{return true,true}
    af,bf:=a.File(),b.File()
    if af==nil||bf==nil{
        if af!=bf{return false,true}
    }else if af!=bf{
        same,known:=rt.SourceCanonicalPathEqual(af,bf)
        if !known||!same{return same,known}
    }
    same,known:=scopedSourceLineColumnEqual(a.Start(),b.Start())
    if !known||!same{return same,known}
    ae,ad:=a.End().Unpack();be,bd:=b.End().Unpack()
    if ad!=bd{return false,true}
    if !ad{return true,true}
    return scopedSourceLineColumnEqual(ae,be)
}

type scopedSourceOriginValue struct{tag string; pos *vpr.SourcePosition; sourceTag string; origin AbstractOrigin; annotation Annotation}
func scopedSourceOriginShape(a AbstractOrigin)(scopedSourceOriginValue,bool){
    switch x:=a.(type){
    case Origin:return scopedSourceOriginValue{tag:"Origin",pos:x.Pos,sourceTag:x.SourceTag},true
    case AnnotatedOrigin:return scopedSourceOriginValue{tag:"AnnotatedOrigin",origin:x.Origin,annotation:x.Annotation},true
    // Actual Gobra producers above use value projections. Unproven
    // alternate pointer/cyclic origins are not silently flattened.
    }
    return scopedSourceOriginValue{},false
}
func ScopedSourceOriginEqual(a,b AbstractOrigin)(bool,bool){
    x,ok:=scopedSourceOriginShape(a);if !ok{return false,false}
    y,ok:=scopedSourceOriginShape(b);if !ok{return false,false}
    if x.tag!=y.tag{return false,true}
    if x.tag=="Origin"{
        same,known:=ScopedSourcePositionEqual(x.pos,y.pos)
        if !known||!same{return same,known}
        return scopedSourceMetadataStringEqual(x.sourceTag,y.sourceTag)
    }
    same,known:=ScopedSourceOriginEqual(x.origin,y.origin)
    if !known||!same{return same,known}
    return ScopedSourceAnnotationEqual(x.annotation,y.annotation)
}

// Parser.Single is a case class with source PNode and origin in its
// sole parameter list. Source Internal and Unsourced are distinct
// singletons. No accessor that forces Unsourced.origin is called.
func ScopedSourceParserInfoEqual(a,b ParserInfo)(bool,bool){
    switch x:=a.(type){
    case *ParserInternal:
        if x!=ParserInternalSingleton{return false,false}
        switch y:=b.(type){
        case *ParserInternal:if y!=ParserInternalSingleton{return false,false};return true,true
        case *ParserUnsourced:if y!=ParserUnsourcedSingleton{return false,false};return false,true
        case *ParserSingle:if y==nil{return false,false};return false,true
        }
    case *ParserUnsourced:
        if x!=ParserUnsourcedSingleton{return false,false}
        switch y:=b.(type){
        case *ParserInternal:if y!=ParserInternalSingleton{return false,false};return false,true
        case *ParserUnsourced:if y!=ParserUnsourcedSingleton{return false,false};return true,true
        case *ParserSingle:if y==nil{return false,false};return false,true
        }
    case *ParserSingle:
        if x==nil{return false,false}
        switch y:=b.(type){
        case *ParserInternal:if y!=ParserInternalSingleton{return false,false};return false,true
        case *ParserUnsourced:if y!=ParserUnsourcedSingleton{return false,false};return false,true
        case *ParserSingle:
            if y==nil{return false,false}
            if x==y{return true,true}
            same,known:=frontend.ScopedAstExactProductEqual(x.PNode,y.PNode)
            if !known||!same{return same,known}
            return ScopedSourceOriginEqual(x.Src,y.Src)
        }
    }
    return false,false
}

// Actual Source.Origin/AnnotatedOrigin product hash in first-list order.
// SourcePosition.HashCode is the separately corrected eager val from
// Common.StructuralEquality; no path-string hash is substituted.
func ScopedSourceOriginHash(a AbstractOrigin)(uint32,bool){
    x,known:=scopedSourceOriginShape(a);if !known{return 0,false}
    if x.tag=="Origin"{
        var pos uint32
        if x.pos!=nil{pos=uint32(x.pos.HashCode())}
        tag,known:=util.ScalaUTF16StringHash(x.sourceTag);if !known{return 0,false}
        return util.ScalaCaseClassValueHash("Origin",pos,tag)
    }
    origin,known:=ScopedSourceOriginHash(x.origin);if !known{return 0,false}
    annotation,known:=ScopedSourceAnnotationHash(x.annotation);if !known{return 0,false}
    return util.ScalaCaseClassValueHash("AnnotatedOrigin",origin,annotation)
}

func ScopedSourceParserInfoHash(a ParserInfo)(uint32,bool){
    switch x:=a.(type){
    case *ParserInternal:
        if x!=ParserInternalSingleton{return 0,false}
        return util.ScalaCaseClassValueHash("Internal")
    case *ParserUnsourced:
        if x!=ParserUnsourcedSingleton{return 0,false}
        // Actual ordinary source singleton; the JVM identity numeric
        // value is unspecified. Reuse the single native source-object
        // hash seed, not a separate per-consumer seed or displayed tag.
        return uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(),x)),true
    case *ParserSingle:
        if x==nil{return 0,false}
        // Actual existing source AST structural hash domain; one shared
        // process seed for its concrete PositionManager/NumBase objects.
        n,known:=frontend.NewSourceNameManagerKeyHashDomain().Hash(x.PNode);if !known{return 0,false}
        origin,known:=ScopedSourceOriginHash(x.Src);if !known{return 0,false}
        return util.ScalaCaseClassValueHash("Single",n,origin)
    }
    return 0,false
}
