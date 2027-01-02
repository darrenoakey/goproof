// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Assignability.scala169–278,299–352 actual selected literal properties.
package implementation
import(
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)
func(t *scopedExprSafety)sourceCompositeValueAssignableIn(s *sourcebase.AttributeScope,n ast.PCompositeVal,typ st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    switch x:=n.(type){
    case *ast.PExpCompositeVal:return t.owner.assignability.SourceAssignableResultIn(s,t.owner.ExprTypeIn(s,x.Exp),typ,mayInit)
    case *ast.PLitCompositeVal:return t.sourceLiteralAssignableIn(s,x.Lit,typ,mayInit)
    }
    panic(scopedReceiverCollectionUnavailable{stage:"actual literal composite value pattern"})
}
func(t *scopedExprSafety)sourceCompositeKeyAssignableIn(s *sourcebase.AttributeScope,n ast.PCompositeKey,typ st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    switch x:=n.(type){
    case *ast.PIdentifierKey:return t.owner.assignability.SourceAssignableResultIn(s,t.owner.IdTypeIn(s,x.Id),typ,mayInit)
    case ast.PCompositeVal:return t.sourceCompositeValueAssignableIn(s,x,typ,mayInit)
    }
    panic(scopedReceiverCollectionUnavailable{stage:"actual literal composite key pattern"})
}
func sourceLiteralAnyKey(elems ast.SourceLiteralElemsVector)bool{
    for i:=0;i<elems.Len();i++{if !elems.At(i).Key.IsEmpty(){return true}}
    return false
}
func sourceLiteralAllKeys(elems ast.SourceLiteralElemsVector)bool{
    for i:=0;i<elems.Len();i++{if elems.At(i).Key.IsEmpty(){return false}}
    return true
}
func sourceLiteralValues(elems ast.SourceLiteralElemsVector)[]ast.PCompositeVal{
    values:=make([]ast.PCompositeVal,elems.Len())
    for i:=range values{values[i]=elems.At(i).Exp}
    return values
}
func(t *scopedExprSafety)sourceLiteralAllElementsAssignable(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector,typ st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    // Actual strict elems.map(_.exp) before propForall foldLeft.
    values:=sourceLiteralValues(elems)
    result:=property.ScopedSourceSuccessProp()
    for _,v:=range values{result=result.And(t.sourceCompositeValueAssignableIn(s,v,typ,mayInit))}
    return result
}
func(t *scopedExprSafety)sourceLiteralAllKeysAssignable(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector,typ st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    keys:=sourceLiteralKeyProjection(elems)
    result:=property.ScopedSourceSuccessProp()
    for _,key:=range keys{result=result.And(t.sourceCompositeKeyAssignableIn(s,key,typ,mayInit))}
    return result
}
func(t *scopedExprSafety)sourceLiteralNamed(s *sourcebase.AttributeScope,elems ast.SourceLiteralElemsVector,kind string,
    contains func(string)bool,apply func(string)st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    initial:=property.ScopedSourceFailedProp(func()string{return "for "+kind+" literals either all or none elements must be keyed"},!sourceLiteralAllKeys(elems))
    // Actual propForall creates one result even for None: Option.map
    // yields None then getOrElse(successProp), not skipping fold entry.
    result:=property.ScopedSourceSuccessProp()
    for i:=0;i<elems.Len();i++{
        elem:=elems.At(i)
        option:=elem.Key
        var mapped ast.SourceAstOption[property.ScopedSourcePropertyResult]
        if option.IsEmpty(){mapped=ast.NewSourceAstNone[property.ScopedSourcePropertyResult]()}else{
            key:=option.Get()
            var r property.ScopedSourcePropertyResult
            if id,ok:=key.(*ast.PIdentifierKey);ok&&contains(id.Id.Name){
                // Actual contains then distinct Map.apply original query.
                r=t.sourceCompositeValueAssignableIn(s,elem.Exp,apply(id.Id.Name),mayInit)
            }else{r=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("got %v but expected field name",key)},true)}
            mapped=ast.NewSourceAstSome(r)
        }
        var r property.ScopedSourcePropertyResult
        if mapped.IsEmpty(){r=property.ScopedSourceSuccessProp()}else{r=mapped.Get()}
        result=result.And(r)
    }
    return initial.And(result)
}
func(t *scopedExprSafety)sourceLiteralPositional(s *sourcebase.AttributeScope,values []ast.PCompositeVal,types []st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    // Original strict zipped pair Vector completes before propForall.
    type pair struct{value ast.PCompositeVal;typ st.Type}
    n:=len(values)
    if len(types)<n{n=len(types)}
    pairs:=make([]pair,n)
    for i:=range pairs{pairs[i]=pair{values[i],types[i]}}
    result:=property.ScopedSourceSuccessProp()
    for _,p:=range pairs{result=result.And(t.sourceCompositeValueAssignableIn(s,p.value,p.typ,mayInit))}
    return result
}
func(t *scopedExprSafety)sourceLiteralAssignableIn(s *sourcebase.AttributeScope,n *ast.PLiteralValue,typ st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    single,ok:=st.Single.Unapply(typ)
    if !ok{return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("cannot assign literal %v to %v",n,typ)},true)}
    elems:=n.Elems
    switch x:=t.owner.underlying.UnderlyingTypeIn(s,single).(type){
    case *st.StructT:
        if elems.Len()==0{return property.ScopedSourceSuccessProp()}
        if sourceLiteralAnyKey(elems){
            if !x.ScopedSourceDerivedMarked(){panic(scopedReceiverCollectionUnavailable{stage:"actual source struct literal ListMap owner"})}
            // Actual s.embedded ++ s.fields order and fresh concat builder.
            fields:=x.ScopedSourceEmbedded().Concat(x.ScopedSourceFields())
            return t.sourceLiteralNamed(s,elems,"struct",fields.Contains,fields.Apply,mayInit)
        }
        if !x.ScopedSourceDerivedMarked(){panic(scopedReceiverCollectionUnavailable{stage:"actual positional struct literal ListMap owner"})}
        if elems.Len()==x.ScopedSourceEmbedded().Size()+x.ScopedSourceFields().Size(){
            values:=sourceLiteralValues(elems)
            entries:=x.ScopedSourceFieldsAndEmbedded().Entries()
            types:=make([]st.Type,len(entries))
            for i,e:=range entries{types[i]=e.Typ}
            return t.sourceLiteralPositional(s,values,types,mayInit)
        }
        return property.ScopedSourceFailedProp(func()string{return "number of arguments does not match structure"},true)
    case *st.AdtClauseT:
        if elems.Len()==0{return property.ScopedSourceSuccessProp()}
        if sourceLiteralAnyKey(elems){
            if !x.ScopedSourceFieldsMarked(){panic(scopedReceiverCollectionUnavailable{stage:"actual source ADT literal Map owner"})}
            fields:=x.ScopedSourceTypeMap()
            contains:=func(key string)bool{
                found,known:=fields.Contains(key)
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ADT field Map.contains"})}
                return found
            }
            apply:=func(key string)st.Type{
                value,found,known:=fields.Get(key)
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ADT field Map.apply"})}
                if !found{panic(rt.NewNoSuchElementException("key not found: "+key))}
                return value
            }
            return t.sourceLiteralNamed(s,elems,"adt",contains,apply,mayInit)
        }
        if !x.ScopedSourceFieldsMarked(){panic(scopedReceiverCollectionUnavailable{stage:"actual positional ADT field Vector owner"})}
        if elems.Len()==len(x.ScopedSourceFieldValues()){
            values:=sourceLiteralValues(elems)
            fields:=x.ScopedSourceFieldValues()
            types:=make([]st.Type,len(fields))
            for i,f:=range fields{types[i]=f.Type}
            return t.sourceLiteralPositional(s,values,types,mayInit)
        }
        return property.ScopedSourceFailedProp(func()string{return "number of arguments does not match adt constructor"},true)
    case *st.ArrayT:
        length,element:=x.Length(),x.Elem()
        return t.sourceIndexedLiteralPropertiesIn(s,elems,length).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.SliceT:
        element:=x.Elem()
        return t.sourceIndexedLiteralPropertiesIn(s,elems,nil).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.GhostSliceT:
        element:=x.Elem()
        return t.sourceIndexedLiteralPropertiesIn(s,elems,nil).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.SequenceT:
        element:=x.Elem()
        return t.sourceIndexedLiteralPropertiesIn(s,elems,nil).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.SetT:
        element:=x.Elem()
        return property.ScopedSourceFailedProp(func()string{return "no elements in the literal must be keyed"},sourceLiteralAnyKey(elems)).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.MultisetT:
        element:=x.Elem()
        return property.ScopedSourceFailedProp(func()string{return "no elements in the literal must be keyed"},sourceLiteralAnyKey(elems)).And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit))
    case *st.MapT:
        key,element:=x.Key(),x.Elem()
        return property.ScopedSourceFailedProp(func()string{return "all elements in the literal must be keyed"},!sourceLiteralAllKeys(elems)).
            And(t.sourceLiteralAllKeysAssignable(s,elems,key,mayInit)).
            And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit)).
            And(t.sourceDifferentConstantLiteralKeysIn(s,elems,key))
    case *st.MathMapT:
        key,element:=x.Key(),x.Elem()
        return property.ScopedSourceFailedProp(func()string{return "all elements in the literal must be keyed"},!sourceLiteralAllKeys(elems)).
            And(t.sourceLiteralAllKeysAssignable(s,elems,key,mayInit)).
            And(t.sourceLiteralAllElementsAssignable(s,elems,element,mayInit)).
            And(t.sourceDifferentConstantLiteralKeysIn(s,elems,key))
    default:return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("cannot assign literal to %v",x)},true)
    }
}
