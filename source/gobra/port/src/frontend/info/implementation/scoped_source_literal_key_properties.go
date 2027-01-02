// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Assignability.scala299–352 selected actual literal key properties;
// strict Vector.distinct uses previously reviewed Scala mutable HashSet.
package implementation
import(
    "math/big"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
)
func sourceLiteralBigIntOps()*scalachamp.Ops[*big.Int]{
    ops,known:=scalachamp.NewOps(util.ScalaBigIntValueHash,
        func(a,b *big.Int)(bool,bool){if a==nil||b==nil{return false,false};return a.Cmp(b)==0,true},
        func(a,b *big.Int)(bool,bool){if a==nil||b==nil{return false,false};return a==b,true})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual literal BigInt key law"})}
    return ops
}
func sourceLiteralBoolOps()*scalachamp.Ops[bool]{
    ops,known:=scalachamp.NewOps(func(v bool)(uint32,bool){if v{return 1231,true};return 1237,true},
        func(a,b bool)(bool,bool){return a==b,true},
        func(a,b bool)(bool,bool){return a==b,true})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual literal Boolean key law"})}
    return ops
}
func sourceLiteralStringOps()*scalachamp.Ops[util.GoString]{
    ops,known:=scalachamp.NewOps(util.SourceGoStringHash,util.SourceGoStringEqual,util.SourceGoStringSame)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual literal GoString key law"})}
    return ops
}
func sourceLiteralKeyProjection(elems ast.SourceLiteralElemsVector)[]ast.PCompositeKey{
    // Original elems.flatMap(_.key) completes before any key callback.
    var result []ast.PCompositeKey
    for i:=0;i<elems.Len();i++{
        option:=elems.At(i).Key
        if !option.IsEmpty(){result=append(result,option.Get())}
    }
    return result
}
func(t *scopedExprSafety)sourceIndexedLiteralPropertiesIn(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector,limit *big.Int)property.ScopedSourcePropertyResult{
    keys:=sourceLiteralKeyProjection(elems)
    notConstant:=false
    for _,key:=range keys{
        if t.owner.constantIndexKeySourceIn(s,key).IsEmpty(){notConstant=true;break}
    }
    result:=property.ScopedSourceFailedProp(func()string{return "expected integers as keys in the literal"},notConstant)
    // Actual independent keyElementIndices per property. Source distinct
    // uses BigInt value law, not native key-string normalization.
    indices:=t.owner.sourceKeyElementIndicesIn(s,elems).values()
    unique,known:=scalachamp.SourceStrictVectorDistinct(indices,sourceLiteralBigIntOps())
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual literal index Vector.distinct"})}
    result=result.And(property.ScopedSourceFailedProp(func()string{return "found overlapping keys"},len(unique)!=len(indices)))
    negative:=false
    for _,v:=range t.owner.sourceKeyElementIndicesIn(s,elems).values(){if v.Sign()<0{negative=true;break}}
    result=result.And(property.ScopedSourceFailedProp(func()string{return "found negative keys"},negative))
    if limit!=nil{
        outside:=false
        for _,v:=range t.owner.sourceKeyElementIndicesIn(s,elems).values(){if limit.Cmp(v)<=0{outside=true;break}}
        result=result.And(property.ScopedSourceFailedProp(func()string{return "found out-of-bound keys"},outside))
    }
    return result
}
func sourceLiteralConstantKeysDifferent[K any](elems ast.SourceLiteralElemsVector,eval func(ast.PExpression)ast.SourceAstOption[K],ops *scalachamp.Ops[K])property.ScopedSourcePropertyResult{
    // Actual strict map(constVal(eval)) then filter(_.isDefined) then
    // separate map(_.get). No interleaving a distinct hash with eval.
    mapped:=make([]ast.SourceAstOption[K],elems.Len())
    for i:=range mapped{
        key:=elems.At(i).Key
        if !key.IsEmpty(){
            if exp,ok:=key.Get().(*ast.PExpCompositeVal);ok{
                mapped[i]=eval(exp.Exp)
                continue
            }
        }
        mapped[i]=ast.NewSourceAstNone[K]()
    }
    options:=newSourceLiteralKeyVector(mapped)
    filtered:=sourceLiteralKeyFilter(options,func(option ast.SourceAstOption[K])bool{return option.IsDefined()})
    keys:=make([]K,len(filtered.values()))
    for i,option:=range filtered.values(){keys[i]=option.Get()}
    actualKeys:=newSourceLiteralKeyVector(keys)
    distinct,known:=scalachamp.SourceStrictVectorDistinct(actualKeys.values(),ops)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual literal constant keys Vector.distinct"})}
    return property.ScopedSourceFailedProp(func()string{return "key appears twice in map literal"},len(distinct)!=len(actualKeys.values()))
}
func(t *scopedExprSafety)sourceDifferentConstantLiteralKeysIn(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector,key st.Type)property.ScopedSourcePropertyResult{
    o:=t.owner
    // Original evaluation function selection once, IntT then BooleanT
    // then StringT; unsupported type callback actually returns None.
    u:=o.underlying.UnderlyingTypeIn(s,key)
    if _,integer:=u.(*st.IntT);integer{
        return sourceLiteralConstantKeysDifferent(elems,func(e ast.PExpression)ast.SourceAstOption[*big.Int]{return o.constants.intConstantEvaluationSourceIn(s,e)},sourceLiteralBigIntOps())
    }
    if u==st.BooleanT{
        return sourceLiteralConstantKeysDifferent(elems,func(e ast.PExpression)ast.SourceAstOption[bool]{return o.boolConstantEvaluationSourceIn(s,e)},sourceLiteralBoolOps())
    }
    if u==st.StringT{
        return sourceLiteralConstantKeysDifferent(elems,func(e ast.PExpression)ast.SourceAstOption[util.GoString]{return t.strings.ApplyIn(s,e)},sourceLiteralStringOps())
    }
    return sourceLiteralConstantKeysDifferent(elems,func(ast.PExpression)ast.SourceAstOption[bool]{return ast.NewSourceAstNone[bool]()},sourceLiteralBoolOps())
}
