// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Assignability.scala17–22 declarableTo and Member/StmtTyping
// source arguments. No inverse promotion of arbitrary native results.
package implementation
import(
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)
func(a *scopedAssignability)sourceDeclarableResultIn(s *sourcebase.AttributeScope,right st.ScopedSourceFrontendTypeVector,typ ast.SourceAstOption[st.Type],left st.ScopedSourceFrontendTypeVector,mayInit bool)property.ScopedSourcePropertyResult{
    if typ.IsEmpty(){return a.SourceMultiResultIn(s,right,left,mayInit)}
    // Original propForall on right (all callbacks run, fold with And).
    target:=typ.Get()
    size,known:=right.ScopedSourceSize()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual declarableTo right Type Vector"})}
    result:=property.ScopedSourceSuccessProp()
    for i:=0;i<size;i++{result=result.And(a.SourceAssignableResultIn(s,right.ScopedSourceAt(i),target,mayInit))}
    return result
}
func(o *scopedLocalTypingOwner)sourceDeclarationResultIn(s *sourcebase.AttributeScope,right ast.SourceInvokeArgsVector,typ ast.SourceAstOption[ast.PType],left ast.SourceDefLikeIDsVector,mayInit bool)property.ScopedSourcePropertyResult{
    // Original argument order right.map then typ.map then left.map, even
    // when declared Some causes declarableTo to ignore the final vector.
    r:=st.ScopedSourceMapInvocationTypes(right,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
    var t ast.SourceAstOption[st.Type]
    if typ.IsEmpty(){t=ast.NewSourceAstNone[st.Type]()}else{t=ast.NewSourceAstSome(o.SymbTypeIn(s,typ.Get()))}
    l:=st.ScopedSourceMapDefLikeIdTypes(left,func(id ast.PDefLikeId)st.Type{return o.IdTypeIn(s,id)})
    return o.assignability.sourceDeclarableResultIn(s,r,t,l,mayInit)
}
