// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Actual selected FunctionLit.typ and FunctionT primary constructor,
// Program.scala1194–1206,1409–1417; source Vector first-list
// retained through equalsWithoutMod/withAddressability.
package internal
import(
    "reflect"
    "gobra-direct/theory"
)
type sourceFunctionTypeVectors struct{
    self *FunctionT
    args,res SourceDesugarResultVector[Type]
}
func sourceInternalTypeRef(a,b Type)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourceInternalTypeVectorBound(v SourceDesugarResultVector[Type],native []Type)bool{
    if !v.known()||v.Len()!=len(native){return false}
    for i,x:=range native{if !sourceInternalTypeRef(v.At(i),x){return false}}
    return true
}
func(x *FunctionT)ScopedSourceFunctionTypeVectors()(SourceDesugarResultVector[Type],SourceDesugarResultVector[Type],bool){
    if x==nil||x.sourceTypeVectors==nil||x.sourceTypeVectors.self!=x{return SourceDesugarResultVector[Type]{},SourceDesugarResultVector[Type]{},false}
    v:=x.sourceTypeVectors
    if !sourceInternalTypeVectorBound(v.args,x.Args)||!sourceInternalTypeVectorBound(v.res,x.Res){return SourceDesugarResultVector[Type]{},SourceDesugarResultVector[Type]{},false}
    return v.args,v.res,true
}
func NewSourceFunctionT(args,res SourceDesugarResultVector[Type],addr theory.Addressability)*FunctionT{
    p:=NewFunctionT(args.Values(),res.Values(),addr)
    p.sourceTypeVectors=&sourceFunctionTypeVectors{self:p,args:args,res:res}
    return p
}
func sourceParameterTypes[A Typed](v SourceDesugarResultVector[A])SourceDesugarResultVector[Type]{
    mapped:=make([]Type,v.Len())
    for i:=range mapped{mapped[i]=v.At(i).GetTyp()}
    return NewSourceDesugarResultVectorFromMappedResult(mapped)
}
func sourceInternalTypeVectorEqual(a,b SourceDesugarResultVector[Type])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i,x:=range a.retainedValues(){equal,known:=ScopedSourceInternalTypeEqual(x,b.At(i));if !known||!equal{return equal,known}}
    return true,true
}
func sourceInternalTypeVectorHash(v SourceDesugarResultVector[Type])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,x:=range v.retainedValues(){h,known:=ScopedSourceInternalTypeHash(x);if !known{return 0,false};hashes=append(hashes,h)}
    return scalaVectorHash(hashes),true
}
func sourceTypeZipForall(a,b SourceDesugarResultVector[Type])bool{
    // Actual strict shorter Vector.zip before the forall callback.
    type pair struct{left,right Type}
    pairs:=make([]*pair,min(a.Len(),b.Len()))
    for i:=range pairs{pairs[i]=&pair{left:a.At(i),right:b.At(i)}}
    zipped:=NewSourceDesugarResultVectorFromMappedResult(pairs)
    for i:=0;i<zipped.Len();i++{p:=zipped.At(i);if !p.left.EqualsWithoutMod(p.right){return false}}
    return true
}

// Actual one-Vector first-list TupleT and PredT primary constructors.
type sourceSingleTypeVectorOwner struct{
    self Type
    vector SourceDesugarResultVector[Type]
}
func sourceSingleTypeVector(o *sourceSingleTypeVectorOwner,self Type,native []Type)(SourceDesugarResultVector[Type],bool){
    if o==nil||o.self!=self||!sourceInternalTypeVectorBound(o.vector,native){return SourceDesugarResultVector[Type]{},false}
    return o.vector,true
}
func(x *TupleT)ScopedSourceTypeVector()(SourceDesugarResultVector[Type],bool){
    if x==nil{return SourceDesugarResultVector[Type]{},false}
    return sourceSingleTypeVector(x.sourceTypeVector,x,x.Ts)
}
func(x *PredT)ScopedSourceTypeVector()(SourceDesugarResultVector[Type],bool){
    if x==nil{return SourceDesugarResultVector[Type]{},false}
    return sourceSingleTypeVector(x.sourceTypeVector,x,x.Args)
}
func NewSourceTupleT(ts SourceDesugarResultVector[Type],addr theory.Addressability)*TupleT{
    p:=NewTupleT(ts.Values(),addr)
    p.sourceTypeVector=&sourceSingleTypeVectorOwner{self:p,vector:ts}
    return p
}
func NewSourcePredT(args SourceDesugarResultVector[Type],addr theory.Addressability)*PredT{
    p:=NewPredT(args.Values(),addr)
    p.sourceTypeVector=&sourceSingleTypeVectorOwner{self:p,vector:args}
    return p
}
func sourceMathAddressabilityMap(v SourceDesugarResultVector[Type])SourceDesugarResultVector[Type]{
    mapped:=make([]Type,v.Len())
    for i:=range mapped{mapped[i]=v.At(i).WithAddressability(theory.MathDataStructureElement)}
    return NewSourceDesugarResultVectorFromMappedResult(mapped)
}
