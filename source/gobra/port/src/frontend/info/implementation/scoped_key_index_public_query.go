// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Assignability.scala areAllKeysConstant and keyElementIndices.
// The public Desugar query and the retained literal checks evaluate
// the same actual integer-constant attribute on the same owner.
package implementation

import (
    "math/big"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

func (o *scopedLocalTypingOwner) constantIndexKeySourceIn(s *sourcebase.AttributeScope,key ast.PCompositeKey)ast.SourceAstOption[*big.Int]{
    switch k:=key.(type){
    case *ast.PExpCompositeVal:return o.constants.intConstantEvaluationSourceIn(s,k.Exp)
    case *ast.PIdentifierKey:
        // Original fresh PNamedOperand wrapper, same identifier/context.
        return o.constants.intConstantEvaluationSourceIn(s,ast.NewPNamedOperand(k.Id))
    default:return ast.NewSourceAstNone[*big.Int]()
    }
}
func (o *scopedLocalTypingOwner) constantIndexKeyIn(s *sourcebase.AttributeScope,key ast.PCompositeKey) (*big.Int,bool) {
    value:=o.constantIndexKeySourceIn(s,key)
    if value.IsEmpty(){return nil,false}
    return new(big.Int).Set(value.Get()),true
}
// Actual source elems.map(_.key).zipWithIndex.map. The first two
// complete Vectors precede all key-constant callbacks. The tuple and
// result retain their actual source references.
type sourceLiteralKeyIndexPair struct{
    key ast.SourceAstOption[ast.PCompositeKey]
    index int32
}
func(o *scopedLocalTypingOwner)sourceKeyElementIndicesIn(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector)sourceLiteralKeyVector[*big.Int]{
    size:=elems.Len()
    if int64(size)>2147483647{panic(scopedReceiverCollectionUnavailable{stage:"source keyElementIndices size"})}
    keys:=make([]ast.SourceAstOption[ast.PCompositeKey],size)
    for i:=range keys{keys[i]=elems.At(i).Key}
    keyVector:=newSourceLiteralKeyVector(keys)
    pairs:=make([]*sourceLiteralKeyIndexPair,size)
    for i,key:=range keyVector.values(){pairs[i]=&sourceLiteralKeyIndexPair{key:key,index:int32(i)}}
    zipped:=newSourceLiteralKeyVector(pairs)
    result:=make([]*big.Int,size)
    for i,pair:=range zipped.values(){
        if !pair.key.IsEmpty(){
            value:=o.constantIndexKeySourceIn(s,pair.key.Get())
            if !value.IsEmpty(){result[i]=value.Get();continue}
        }
        // Original BigInt(i) by-name default, only for None/unmatched.
        result[i]=big.NewInt(int64(pair.index))
    }
    return newSourceLiteralKeyVector(result)
}
// Existing external consumer still has a native BigInt projection
// boundary. Only the retained actual input Vector enters the source path.
type ScopedSourceKeyIndicesVector struct{source sourceLiteralKeyVector[*big.Int]}
func(v ScopedSourceKeyIndicesVector)Len()int{return len(v.source.values())}
func(v ScopedSourceKeyIndicesVector)AtValue(i int)*big.Int{
    // Immutable source numeric value projection only; caller cannot
    // mutate the retained source constant or claim BigInt reference.
    return new(big.Int).Set(v.source.values()[i])
}
func(t *TypeInfoImpl)ScopedKeyElementIndicesSourceIn(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector)ScopedSourceKeyIndicesVector{
    q:=t.scopedTypeQueriesIn(s)
    return ScopedSourceKeyIndicesVector{source:q.owner.sourceKeyElementIndicesIn(q.scope,elems)}
}
func(t *TypeInfoImpl)ScopedKeyElementIndicesForLiteralIn(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector)[]*big.Int{
    v:=t.ScopedKeyElementIndicesSourceIn(s,elems)
    out:=make([]*big.Int,v.Len())
    for i:=range out{out[i]=v.AtValue(i)}
    return out
}

func (o *scopedLocalTypingOwner) KeyElementIndicesIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement) []*big.Int {
    // The upstream strict elems.map(_.key).zipWithIndex is complete
    // before it evaluates any key's integer-constant attribute.
    keys:=make([]ast.SourceAstOption[ast.PCompositeKey],len(elems))
    for i,e:=range elems { keys[i]=e.Key }
    nums:=make([]*big.Int,len(keys))
    for i,key:=range keys {
        if key.IsDefined() {
            if num,ok:=o.constantIndexKeyIn(s,key.Get()); ok {
                nums[i]=num
                continue
            }
        }
        // getOrElse(BigInt(i)) uses the source element index, not the
        // preceding key plus one, and evaluates only for the None case.
        nums[i]=big.NewInt(int64(i))
    }
    return nums
}

func (q scopedTypeQueryView) KeyElementIndices(elems []*ast.PKeyedElement) []*big.Int {
    return q.owner.KeyElementIndicesIn(q.scope,elems)
}
