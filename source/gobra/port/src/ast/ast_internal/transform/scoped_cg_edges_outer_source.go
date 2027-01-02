// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned CGEdgesTerminationTransform.scala:25–255.
// Actual scoped source traversal/guard dispatch and final construction.
// Kept dormant until the full nested source product/rewriter and actual
// Program collection occurrence dependencies are closed.
package transform

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
)

// Exact source sanity condition in the two non-original-receiver cases:
// table.lookupImplementations(m.receiver.typ.asInstanceOf[InterfaceT])
//      .contains(t). The SortedSet uses its retained Ordering, not Type ==.
// The source false-condition rendered diagnostic and source invalid cast
// are not yet admitted; technical refusal cannot be treated as success.
func scopedCGEdgesEmbeddedReceiver(table *in.LookupTable,receiver *in.ParameterIn,t *in.InterfaceT)bool{
    recvT,ok:=receiver.GetTyp().(*in.InterfaceT)
    if !ok||recvT==nil{return false}
    values,selected:=table.ScopedSourceLookupImplementations(recvT)
    if !selected{return false}
    contains,known:=values.Contains(t)
    return known&&contains
}

func scopedCGEdgesSourceMethod(c scopedCGEdgesChanges,table *in.LookupTable,t *in.InterfaceT,
    proxy *in.MethodProxy,implementations scalasorted.Set[in.Type],
)(scopedCGEdgesChanges,bool){
    if proxy==nil{return scopedCGEdgesChanges{},false}
    switch m:=table.LookupMethod(proxy).(type){
    case *in.Method:
        if m==nil{return scopedCGEdgesChanges{},false}
        // Original first case: nonEmpty && receiver.typ == t.
        if len(m.TerminationMeasures)!=0{
            if m.Receiver==nil{return scopedCGEdgesChanges{},false}
            same,known:=in.ScopedSourceInternalTypeEqual(m.Receiver.GetTyp(),t)
            if !known{return scopedCGEdgesChanges{},false}
            if same{return scopedCGEdgesImpureBody(c,table,m,proxy,implementations)}
        }
        // Original second case independently evaluates nonEmpty and !=.
        // Do not reuse the first failed comparison or extract receiver
        // type before the source guard requires it.
        if len(m.TerminationMeasures)!=0{
            same,known:=in.ScopedSourceInternalTypeEqual(m.Receiver.GetTyp(),t)
            if !known{return scopedCGEdgesChanges{},false}
            if !same&&!scopedCGEdgesEmbeddedReceiver(table,m.Receiver,t){
                return scopedCGEdgesChanges{},false
            }
        }
        return c,true
    case *in.PureMethod:
        if m==nil{return scopedCGEdgesChanges{},false}
        // Original third case: nonEmpty && receiver.typ == t.
        if len(m.TerminationMeasures)!=0{
            if m.Receiver==nil{return scopedCGEdgesChanges{},false}
            same,known:=in.ScopedSourceInternalTypeEqual(m.Receiver.GetTyp(),t)
            if !known{return scopedCGEdgesChanges{},false}
            if same{return scopedCGEdgesPureBody(c,table,m,proxy,implementations)}
        }
        // Original fourth case: independently evaluated nonEmpty && !=.
        if len(m.TerminationMeasures)!=0{
            same,known:=in.ScopedSourceInternalTypeEqual(m.Receiver.GetTyp(),t)
            if !known{return scopedCGEdgesChanges{},false}
            if !same&&!scopedCGEdgesEmbeddedReceiver(table,m.Receiver,t){
                return scopedCGEdgesChanges{},false
            }
        }
        return c,true
    case *in.BuiltInMethod:
        if m==nil{return scopedCGEdgesChanges{},false}
        // The source remaining MethodLikeMember case does nothing.
        return c,true
    default:return scopedCGEdgesChanges{},false
    }
}

func scopedCGEdgesTransform(p *in.Program)(*in.Program,bool){
    if p==nil{return nil,false}
    table:=p.Table
    changes,known:=scopedCGEdgesEmptyChanges(table)
    if !known{return nil,false}
    // Source table.getMembers.foreach (immutable Map's actual iteration).
    members,selected:=table.ScopedSourceMembers()
    if !selected{return nil,false}
    complete:=members.Each(func(entry scalachamp.MapEntry[in.Type,scalasorted.Set[in.MemberProxy]])bool{
        t,ok:=entry.Key.(*in.InterfaceT)
        if !ok{return true} // original non-interface wildcard
        if t==nil{return false}
        // This lookup is evaluated once for each matched interface,
        // before inspecting proxies, even if the proxy Set is empty.
        implementations,selected:=table.ScopedSourceLookupImplementations(t)
        if !selected{return false}
        return entry.Value.Each(func(p in.MemberProxy)bool{
            proxy,ok:=p.(*in.MethodProxy)
            if !ok{return true} // original non-method wildcard
            var known bool
            changes,known=scopedCGEdgesSourceMethod(changes,table,t,proxy,implementations)
            return known
        })
    })
    if !complete{return nil,false}
    return changes.finish(p)
}
