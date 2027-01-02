// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// TypeTyping.scala241–300 actual visited source Set[String] membership,
// independent underlying Option guard/get, and recursion context.
package implementation

import(
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "unicode/utf8"
)
func sourceCyclicTypeVisited(name ast.SourceAstOption[*ast.PIdnDef])scalachamp.Set[string]{
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true},
        func(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return false,true})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type String Set law"})}
    set,known:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type Set.empty"})}
    // Original name.map(_.name).toSet: actual option map before singleton.
    var mapped ast.SourceAstOption[string]
    if name.IsEmpty(){mapped=ast.NewSourceAstNone[string]()}else{mapped=ast.NewSourceAstSome(name.Get().Name)}
    if !mapped.IsEmpty(){set=sourceCyclicTypeAdd(set,mapped.Get())}
    return set
}
func sourceCyclicTypeAdd(set scalachamp.Set[string],name string)scalachamp.Set[string]{
    if !utf8.ValidString(name){panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type String"})}
    result,known:=set.Add(name)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type Set inclusion"})}
    return result
}
func sourceCyclicTypeContains(set scalachamp.Set[string],name string)bool{
    if !utf8.ValidString(name){panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type String"})}
    found,known:=set.Contains(name)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual cyclic type Set contains"})}
    return found
}
func(t *scopedComplexTypeChecks)sourceCyclicStructIn(s *sourcebase.AttributeScope,n *ast.PStructType,name ast.SourceAstOption[*ast.PIdnDef])bool{
    return t.sourceCyclicStructVisit(s,n,sourceCyclicTypeVisited(name),t.u)
}
func(t *scopedComplexTypeChecks)sourceCyclicStructVisit(s *sourcebase.AttributeScope,n *ast.PStructType,visited scalachamp.Set[string],ctx scopedUnderlyingContext)bool{
    // Original field map then separate embedded map then concatenation.
    // The native projection of these private AST values is not a new
    // source Vector identity witness; only actual exists demand is used.
    fieldOwner:=n.Fields()
    fields:=make([]ast.PType,fieldOwner.Len())
    for i:=range fields{fields[i]=fieldOwner.At(i).Typ}
    embeddedOwner:=n.Embedded()
    embedded:=make([]ast.PType,embeddedOwner.Len())
    for i:=range embedded{embedded[i]=embeddedOwner.At(i).Typ.GetTyp()}
    all:=append(fields,embedded...)
    for _,field:=range all{
        var named ast.PUnqualifiedTypeName
        switch x:=field.(type){
        case *ast.PStructType:
            if t.sourceCyclicStructVisit(s,x,visited,t.u){return true}
        case ast.PUnqualifiedTypeName:named=x
        case *ast.PArrayType:named,_=x.Elem.(ast.PUnqualifiedTypeName)
        }
        if named==nil{continue}
        if sourceCyclicTypeContains(visited,named.GetName()){return true}
        first:=ctx.UnderlyingTypeWithCtxPIn(s,named)
        if _,isStruct:=first.typ.(*ast.PStructType);!first.present||!isStruct{continue}
        // Source guard isUnderlyingStructType(...).isDefined then
        // a separate isUnderlyingStructType(...).get in the branch.
        second:=ctx.UnderlyingTypeWithCtxPIn(s,named)
        child,known:=second.typ.(*ast.PStructType)
        if !second.present||!known{panic(scopedReceiverCollectionUnavailable{stage:"actual cached underlying struct changed after guard"})}
        if t.sourceCyclicStructVisit(s,child,sourceCyclicTypeAdd(visited,named.GetName()),second.context){return true}
    }
    return false
}
func(t *scopedComplexTypeChecks)sourceCyclicInterfaceIn(s *sourcebase.AttributeScope,n *ast.PInterfaceType,name ast.SourceAstOption[*ast.PIdnDef])bool{
    return t.sourceCyclicInterfaceVisit(s,n,sourceCyclicTypeVisited(name),t.u)
}
func(t *scopedComplexTypeChecks)sourceCyclicInterfaceVisit(s *sourcebase.AttributeScope,n *ast.PInterfaceType,visited scalachamp.Set[string],ctx scopedUnderlyingContext)bool{
    embeddedOwner:=n.Embedded
    fields:=make([]ast.PType,embeddedOwner.Len())
    for i:=range fields{fields[i]=embeddedOwner.At(i).Typ}
    for _,field:=range fields{
        named,known:=field.(ast.PUnqualifiedTypeName)
        if !known{continue}
        if sourceCyclicTypeContains(visited,named.GetName()){return true}
        first:=ctx.UnderlyingTypeWithCtxPIn(s,named)
        if _,isInterface:=first.typ.(*ast.PInterfaceType);!first.present||!isInterface{continue}
        second:=ctx.UnderlyingTypeWithCtxPIn(s,named)
        child,known:=second.typ.(*ast.PInterfaceType)
        if !second.present||!known{panic(scopedReceiverCollectionUnavailable{stage:"actual cached underlying interface changed after guard"})}
        if t.sourceCyclicInterfaceVisit(s,child,sourceCyclicTypeAdd(visited,named.GetName()),second.context){return true}
    }
    return false
}
