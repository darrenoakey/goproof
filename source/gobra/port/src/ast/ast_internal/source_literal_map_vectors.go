// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala984,1278; Desugar.scala actual map literal Writer sequence.
// Retain the selected original Vector of freshly constructed Tuple2 values.
package internal

import(
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type SourceLiteralMapEntry = struct{F0 Expr; F1 Expr}
type sourceLiteralMapVectorOwner struct{
    self Node
    vector SourceDesugarResultVector[*SourceLiteralMapEntry]
    snapshot []SourceLiteralMapEntry
}
func sourceLiteralMapVector(o *sourceLiteralMapVectorOwner,self Node,native []SourceLiteralMapEntry)(SourceDesugarResultVector[*SourceLiteralMapEntry],bool){
    if o==nil||o.self!=self||!o.vector.known(){return SourceDesugarResultVector[*SourceLiteralMapEntry]{},false}
    actual:=o.vector.retainedValues()
    if len(actual)!=len(native)||len(actual)!=len(o.snapshot){return SourceDesugarResultVector[*SourceLiteralMapEntry]{},false}
    for i,p:=range actual{
        if p==nil||!sourceLiteralExprRef(p.F0,o.snapshot[i].F0)||!sourceLiteralExprRef(p.F1,o.snapshot[i].F1)||
            !sourceLiteralExprRef(p.F0,native[i].F0)||!sourceLiteralExprRef(p.F1,native[i].F1){return SourceDesugarResultVector[*SourceLiteralMapEntry]{},false}
    }
    return o.vector,true
}
func sourceLiteralMapProduct(o *sourceLiteralMapVectorOwner,self Node,native []SourceLiteralMapEntry)(any,bool){
    if o==nil{return native,true}
    v,known:=sourceLiteralMapVector(o,self,native)
    if !known{return nil,false}
    return v,true
}
func sourceLiteralMapVectorEqual(a,b SourceDesugarResultVector[*SourceLiteralMapEntry])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b)
    if !known||same{return same,known}
    x,y:=a.retainedValues(),b.retainedValues()
    if len(x)!=len(y){return false,true}
    for i,p:=range x{
        q:=y[i]
        if p==nil||q==nil{return false,false}
        if p==q{continue}
        same,known:=ScopedCGExprEqual(p.F0,q.F0);if !known||!same{return same,known}
        same,known=ScopedCGExprEqual(p.F1,q.F1);if !known||!same{return same,known}
    }
    return true,true
}
func sourceLiteralMapVectorHash(v SourceDesugarResultVector[*SourceLiteralMapEntry])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,p:=range v.retainedValues(){
        if p==nil{return 0,false}
        key,known:=ScopedCGExprHash(p.F0);if !known{return 0,false}
        value,known:=ScopedCGExprHash(p.F1);if !known{return 0,false}
        h,known:=util.ScalaCaseClassValueHash("Tuple2",key,value);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}
func sourceLiteralMapNative(v SourceDesugarResultVector[*SourceLiteralMapEntry])[]SourceLiteralMapEntry{
    entries:=make([]SourceLiteralMapEntry,v.Len())
    for i,p:=range v.retainedValues(){
        if p==nil{panic(sourceDesugarResultVectorUnavailable{})}
        entries[i]=*p
    }
    return entries
}
func NewSourceMathMapLit(keys Type,values Type,v SourceDesugarResultVector[*SourceLiteralMapEntry],info reporting.ParserInfo)*MathMapLit{
    entries:=sourceLiteralMapNative(v)
    p:=NewMathMapLit(keys,values,entries,info)
    p.sourceLiteralMapEntries=&sourceLiteralMapVectorOwner{self:p,vector:v,snapshot:append([]SourceLiteralMapEntry(nil),entries...)}
    return p
}
func NewSourceNewMapLit(target *LocalVar,keys Type,values Type,v SourceDesugarResultVector[*SourceLiteralMapEntry],info reporting.ParserInfo)*NewMapLit{
    entries:=sourceLiteralMapNative(v)
    p:=NewNewMapLit(target,keys,values,entries,info)
    p.sourceLiteralMapEntries=&sourceLiteralMapVectorOwner{self:p,vector:v,snapshot:append([]SourceLiteralMapEntry(nil),entries...)}
    return p
}
