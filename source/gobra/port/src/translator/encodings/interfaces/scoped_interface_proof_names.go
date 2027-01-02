// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra InterfaceEncoding.scala:858–860.
// Exact typed LookupTable and sorted collection phases, not a replacement
// for the remaining Viper expression substitution or predicate families.
package interfaces

import (
    "slices"
    "unicode/utf16"
    "unicode/utf8"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/translator/context"
    gutil "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedInterfaceMatchingMethod struct{
    itf *in.MethodProxy
    impl in.MemberProxy
}
type scopedInterfaceProofNamePair struct{
    name,proof string
}
func scopedProofStringCompare(a,b string)(int,bool){
    if !utf8.ValidString(a)||!utf8.ValidString(b){return 0,false}
    return slices.Compare(utf16.Encode([]rune(a)),utf16.Encode([]rune(b))),true
}
func scopedProofStringSame(a,b string)(bool,bool){
    if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
    if a!=b{return false,true}
    // No invented String reference witness for independent values.
    return false,false
}

// Original TreeSet.collect, map, map, toMap, each with its actual
// ordering/factory and complete callback phase before the next begins.
// The first sorted set orders by method uniqueName, so final String
// name keys are distinct. Source Map never needs guessed String identity.
// Every unknown source operation is technical, not absence/default.
func scopedInterfaceProofNames(table *in.LookupTable,itf *in.InterfaceT,impl in.Type,ctx context.Context)(scalachamp.Map[string,string],bool){
    members,selected:=table.ScopedSourceLookupMembers(itf)
    if !selected{return scalachamp.Map[string,string]{},false}
    fail:=func(stage string){panic(in.ScopedLookupTableUnavailable{Stage:stage})}

    methodOps,known:=scalasorted.NewOps(
        func(a,b *in.MethodProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)},
        func(a,b *in.MethodProxy)(int,bool){return in.ScopedSourceInternalProxyCompare(a,b)},
    )
    if !known{fail("interface proof method ordering")}
    methods,known:=scalasorted.NewBuilder(methodOps)
    if !known||!members.Each(func(p in.MemberProxy)bool{
        m,ok:=p.(*in.MethodProxy)
        if !ok{return true}
        if _,pure:=ctx.LookupMethod(m).(*in.PureMethod);!pure{return true}
        return methods.Add(m)
    }){fail("interface proof pure-method collect")}
    itfFuncs,known:=methods.Result()
    if !known{fail("interface proof collected methods")}

    matchingOps,known:=scalasorted.NewOps(
        func(a,b *scopedInterfaceMatchingMethod)(bool,bool){return a==b,true},
        func(a,b *scopedInterfaceMatchingMethod)(int,bool){
            order,ok:=in.ScopedSourceInternalProxyCompare(a.itf,b.itf)
            if !ok||order!=0{return order,ok}
            return in.ScopedSourceInternalProxyCompare(a.impl,b.impl)
        },
    )
    if !known{fail("interface proof matching tuple ordering")}
    matching,known:=scalasorted.NewBuilder(matchingOps)
    if !known||!itfFuncs.Each(func(m *in.MethodProxy)bool{
        p,found:=table.LookupMember(impl,m.Name)
        if !found{panic(rt.NewNoSuchElementException("None.get"))}
        return matching.Add(&scopedInterfaceMatchingMethod{itf:m,impl:p})
    }){fail("interface proof matching methods map")}
    matchingFuncs,known:=matching.Result()
    if !known{fail("interface proof matching tuples")}

    nameOps,known:=scalasorted.NewOps(
        func(a,b *scopedInterfaceProofNamePair)(bool,bool){return a==b,true},
        func(a,b *scopedInterfaceProofNamePair)(int,bool){
            order,ok:=scopedProofStringCompare(a.name,b.name)
            if !ok||order!=0{return order,ok}
            return scopedProofStringCompare(a.proof,b.proof)
        },
    )
    if !known{fail("interface proof name tuple ordering")}
    names,known:=scalasorted.NewBuilder(nameOps)
    if !known||!matchingFuncs.Each(func(m *scopedInterfaceMatchingMethod)bool{
        return names.Add(&scopedInterfaceProofNamePair{m.itf.UniqueName,proofName(impl,m.impl,m.itf)})
    }){fail("interface proof name tuple map")}
    namePairs,known:=names.Result()
    if !known{fail("interface proof name tuples")}

    keys,known:=scalachamp.NewOps(gutil.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
        return a==b,true
    },scopedProofStringSame)
    if !known{fail("interface proof name key domain")}
    ops,known:=scalachamp.NewMapOps(keys,scopedProofStringSame)
    if !known{fail("interface proof name map ops")}
    out,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known||!namePairs.Each(func(p *scopedInterfaceProofNamePair)bool{
        return out.Add(p.name,p.proof)
    }){fail("interface proof nameMap.toMap")}
    return out.Result(),true
}
