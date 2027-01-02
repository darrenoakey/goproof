// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06
// TypeTyping.scala:308–333, original containsRedeclarations.
package implementation

import (
    "fmt"
    "reflect"
    "unicode/utf8"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
)

func scopedSourceEmbeddedNameKnown(n ast.PTypeName)bool{
    switch n.(type){
    case *ast.PNamedOperand,*ast.PDot,*ast.PBoolType,*ast.PStringType,*ast.PPermissionType,
      *ast.PIntegerGhostType,*ast.PIntType,*ast.PInt8Type,*ast.PInt16Type,*ast.PInt32Type,
      *ast.PInt64Type,*ast.PRune,*ast.PUIntType,*ast.PUInt8Type,*ast.PUInt16Type,
      *ast.PUInt32Type,*ast.PUInt64Type,*ast.PByte,*ast.PUIntPtr,*ast.PFloat32,*ast.PFloat64:
        return !reflect.ValueOf(n).IsNil()
    default:return false
    }
}

type sourceEmbeddedInterfacePair struct{
    typ *ast.PInterfaceType
    context scopedUnderlyingContext
}
func sourceEmbeddedInterfaceOption(s *sourcebase.AttributeScope,ctx scopedUnderlyingContext,name ast.PTypeName)ast.SourceAstOption[*sourceEmbeddedInterfacePair]{
    r:=ctx.UnderlyingTypeWithCtxPIn(s,name)
    if child,ok:=r.typ.(*ast.PInterfaceType);r.present&&ok{
        return ast.NewSourceAstSome(&sourceEmbeddedInterfacePair{typ:child,context:r.context})
    }
    return ast.NewSourceAstNone[*sourceEmbeddedInterfacePair]()
}
func sourceEmbeddedStringOps()*scalachamp.Ops[string]{
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true},
        // Only source Set builder, iterator and contains. No arbitrary
        // native String reference identity claim or immutable incl path.
        func(string,string)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual embedded String Set operations"})}
    return ops
}
func(t *scopedComplexTypeChecks)sourceEmbeddedMethods(s *sourcebase.AttributeScope,n *ast.PInterfaceType,ctx scopedUnderlyingContext,strings *scalachamp.Ops[string])scalachamp.Set[string]{
    // Original embedded.map(_.typ).toSet, with full map before builder.
    owner:=n.Embedded
    values:=make([]ast.PTypeName,owner.Len())
    for i:=range values{values[i]=owner.At(i).Typ}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    nameOps,known:=scalachamp.NewOps(
        func(n ast.PTypeName)(uint32,bool){if !scopedSourceEmbeddedNameKnown(n){return 0,false};return domain.Hash(n)},
        func(a,b ast.PTypeName)(bool,bool){if !scopedSourceEmbeddedNameKnown(a)||!scopedSourceEmbeddedNameKnown(b){return false,false};return ast.ScopedAstExactProductEqual(a,b)},
        func(ast.PTypeName,ast.PTypeName)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual embedded TypeName Set operations"})}
    builder,known:=scalachamp.NewBuilder(nameOps,scalachamp.SetFactory)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual embedded TypeName Set builder"})}
    for _,name:=range values{
        if !scopedSourceEmbeddedNameKnown(name)||!builder.Add(name){panic(scopedReceiverCollectionUnavailable{stage:"actual embedded TypeName toSet"})}
    }
    // Original Set.flatMap chooses builder from source's actual Set or
    // HashSet iterableFactory, not from transformed count.
    result,known:=scalachamp.FlatMap(builder.Result(),strings,func(name ast.PTypeName)(scalachamp.Batch[string],bool){
        first:=sourceEmbeddedInterfaceOption(s,ctx,name)
        if !first.IsDefined(){
            empty,known:=scalachamp.Empty(strings,scalachamp.SetFactory)
            return scalachamp.FromSet(empty),known
        }
        // Cached second original helper invocation and actual .get.
        pair:=sourceEmbeddedInterfaceOption(s,ctx,name).Get()
        methods:=pair.typ.MethSpecs
        direct:=make([]string,methods.Len())
        for i:=range direct{direct[i]=methods.At(i).Id.Name}
        nested:=t.sourceEmbeddedMethods(s,pair.typ,pair.context,strings)
        // Original mapped method-name Vector ++ recursive Set, complete
        // in that actual iteration order before the outer builder sees it.
        // This private native projection does not publish Vector identity.
        suffix,known:=nested.Elements()
        if !known{return scalachamp.Values([]string(nil)),false}
        all:=append(direct,suffix...)
        for _,name:=range all{if !utf8.ValidString(name){return scalachamp.Values([]string(nil)),false}}
        return scalachamp.Values(all),true
    })
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual embedded TypeName Set.flatMap"})}
    return result
}
func(t *scopedComplexTypeChecks)sourceContainsRedeclarations(s *sourcebase.AttributeScope,n *ast.PInterfaceType)sourceGhostMessagesVector{
    all:=t.sourceEmbeddedMethods(s,n,t.u,sourceEmbeddedStringOps())
    out:=newSourceGhostMessagesBuilder()
    for _,sig:=range n.MethSpecs.Values(){
        label:=fmt.Sprintf("interface redeclares embedded method %s",sig.Id.Name)
        found,known:=all.Contains(sig.Id.Name)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual embedded method String Set.contains"})}
        out.addAll(sourceGhostError(sig,label,found))
    }
    return out.result()
}
