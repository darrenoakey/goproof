// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Assignability.scala51–98 and BaseProperty.scala66–83. Actual retained
// Vector inputs and strict zip/zipAll before source propForall with
// the actual retained assignableTo/PropertyResult source factories.
package implementation

import (
    "fmt"
    "strings"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    ast "gobra-direct/ast/frontend"
)

type sourceAssignableTypePair struct{right,left st.Type}
func sourceAssignableVectorLen(v st.ScopedSourceFrontendTypeVector)int{
    n,ok:=v.ScopedSourceSize()
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual multiAssignableTo Type Vector"})}
    return n
}
func sourceAssignableZip(right,left st.ScopedSourceFrontendTypeVector)[]*sourceAssignableTypePair{
    n:=min(sourceAssignableVectorLen(right),sourceAssignableVectorLen(left))
    pairs:=make([]*sourceAssignableTypePair,n)
    for i:=range pairs{pairs[i]=&sourceAssignableTypePair{right.ScopedSourceAt(i),left.ScopedSourceAt(i)}}
    return pairs
}
func sourceAssignableZipAll(right,left st.ScopedSourceFrontendTypeVector,rightFill,leftFill st.Type)[]*sourceAssignableTypePair{
    nr,nl:=sourceAssignableVectorLen(right),sourceAssignableVectorLen(left)
    pairs:=make([]*sourceAssignableTypePair,max(nr,nl))
    for i:=range pairs{
        r,l:=rightFill,leftFill
        if i<nr{r=right.ScopedSourceAt(i)}
        if i<nl{l=left.ScopedSourceAt(i)}
        pairs[i]=&sourceAssignableTypePair{r,l}
    }
    return pairs
}
func sourceAssignableLastOption(v st.ScopedSourceFrontendTypeVector)ast.SourceAstOption[st.Type]{
    n:=sourceAssignableVectorLen(v)
    if n==0{return ast.NewSourceAstNone[st.Type]()}
    return ast.NewSourceAstSome[st.Type](v.ScopedSourceAt(n-1))
}
func sourceAssignableVectorDiagnostic(v st.ScopedSourceFrontendTypeVector)string{
    names:=make([]string,sourceAssignableVectorLen(v))
    for i:=range names{names[i]=v.ScopedSourceAt(i).String()}
    return "Vector("+strings.Join(names,", ")+")"
}
func(a *scopedAssignability)sourceAssignableForall(s *sourcebase.AttributeScope,pairs []*sourceAssignableTypePair,mayInit bool)property.ScopedSourcePropertyResult{
    // Called only after strict pair Vector construction. Property and
    // propForall fold are the original source result operation.
    type sourcePairProperty struct{gen func(*sourceAssignableTypePair)property.ScopedSourcePropertyResult}
    p:=&sourcePairProperty{gen:func(pair *sourceAssignableTypePair)property.ScopedSourcePropertyResult{
        return a.SourceAssignableResultIn(s,pair.right,pair.left,mayInit)
    }}
    result:=property.ScopedSourceSuccessProp()
    for _,pair:=range pairs{result=result.And(p.gen(pair))}
    return result
}
func(a *scopedAssignability)SourceMultiResultIn(s *sourcebase.AttributeScope,right,left st.ScopedSourceFrontendTypeVector,mayInit bool)property.ScopedSourcePropertyResult{
    switch property.StrictAssignMode(sourceAssignableVectorLen(left),sourceAssignableVectorLen(right)){
    case property.Single:
        if sourceAssignableVectorLen(right)==1{
            if tuple,ok:=right.ScopedSourceAt(0).(*st.InternalTupleT);ok{
                types,known:=tuple.ScopedSourceTupleVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual Single multiAssignableTo tuple Vector"})}
                last:=sourceAssignableLastOption(left)
                if !last.IsEmpty(){
                    if _,variadic:=last.Get().(*st.VariadicT);variadic{
                        return a.SourceMultiResultIn(s,types,left,mayInit)
                    }
                }
            }
        }
        return a.sourceAssignableForall(s,sourceAssignableZip(right,left),mayInit)
    case property.Multi:
        head:=right.ScopedSourceAt(0)
        if assigned,ok:=st.Assign.Unapply(head);ok{
            if tuple,isTuple:=assigned.(*st.InternalTupleT);isTuple{
                types,known:=tuple.ScopedSourceTupleVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual Multi multiAssignableTo tuple Vector"})}
                return a.SourceMultiResultIn(s,types,left,mayInit)
            }
        }
        // Original length comparison short circuits last-element demand.
        if sourceAssignableVectorLen(left)==sourceAssignableVectorLen(right)+1{
            if _,variadic:=left.ScopedSourceAt(sourceAssignableVectorLen(left)-1).(*st.VariadicT);variadic{
                return a.SourceMultiResultIn(s,right,left.ScopedSourceInit(),mayInit)
            }
        }
        return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("got %v but expected tuple type of size %d",head,sourceAssignableVectorLen(left))},true)
    case property.Variadic:
        return a.sourceVariadicAssignableIn(s,right,left,mayInit)
    default:
        return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("cannot assign %d to %d elements",sourceAssignableVectorLen(right),sourceAssignableVectorLen(left))},true)
    }
}
func(a *scopedAssignability)sourceVariadicAssignableIn(s *sourcebase.AttributeScope,right,left st.ScopedSourceFrontendTypeVector,mayInit bool)property.ScopedSourcePropertyResult{
    // Original variadicAssignableTo is an independent property body,
    // with its own StrictAssignMode and lastOption match.
    if property.StrictAssignMode(sourceAssignableVectorLen(left),sourceAssignableVectorLen(right))!=property.Variadic{
        return property.ScopedSourceFailedProp(func()string{return "cannot assign "+sourceAssignableVectorDiagnostic(right)+" to "+sourceAssignableVectorDiagnostic(left)},true)
    }
    last:=sourceAssignableLastOption(left)
    if !last.IsEmpty(){
        if variadic,ok:=last.Get().(*st.VariadicT);ok{
            elem:=variadic.Elem() // original pattern-bound elem once
            dummyFill:=st.UnknownType
            fixed:=left.ScopedSourceInit()
            return a.sourceAssignableForall(s,sourceAssignableZipAll(right,fixed,dummyFill,elem),mayInit)
        }
    }
    return property.ScopedSourceFailedProp(func()string{return "expected the last element of "+sourceAssignableVectorDiagnostic(left)+" to be a variadic type"},true)
}
