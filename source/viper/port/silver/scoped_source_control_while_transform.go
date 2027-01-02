// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Statement.scala171, Rewritable.scala40–94,
// Strategy.scala507–557; Scala Vector0/1 map/equals. Actual selected
// While first-list cond, retained invariant Vector, body. No general Seq.
package silver

import "reflect"

// Actual Vector1 mapElems1 detects first different occurrence, copies
// prefix then fills remaining mapped values; fresh outer occurrence
// even if unchanged. Vector0 maps without a callback and retains id.
func(v ScopedSourceControlWhileInvariants)Map(f func(Exp)(Exp,bool))(ScopedSourceControlWhileInvariants,bool){
    if !v.known()||f==nil{return ScopedSourceControlWhileInvariants{},false}
    if len(v.values)==0{return v,true}
    var changed []Exp
    for i,original:=range v.values{
        mapped,known:=f(original)
        if !known||!scopedSourceOutlineLabelNode(mapped){return ScopedSourceControlWhileInvariants{},false}
        if changed==nil{
            if mapped!=original{changed=make([]Exp,len(v.values));copy(changed[:i],v.values[:i]);changed[i]=mapped}
        }else{changed[i]=mapped}
    }
    values:=v.values;if changed!=nil{values=changed}
    return ScopedSourceControlWhileInvariants{scopedSourceOutlineMappedId(len(values)),values},true
}
func(v ScopedSourceControlWhileInvariants)Equal(other ScopedSourceControlWhileInvariants,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !v.known()||!other.known(){return false,false}
    if v.id==other.id{return true,true}
    if len(v.values)!=len(other.values){return false,true}
    if equal==nil{return false,false}
    for i,e:=range v.values{
        same,known:=equal(e,other.values[i])
        if !known||!same{return same,known}
    }
    return true,true
}
func(v ScopedSourceControlWhileInvariants)Matches(values []Exp)bool{return v.matches(values)}

// Pure case-class first-list field projection, not lazy children.
func ScopedSourceControlWhileFields(stmt *While)(Exp,ScopedSourceControlWhileInvariants,*Seqn,bool){
    if !ScopedSourceControlWhileAdmitted(stmt){return nil,ScopedSourceControlWhileInvariants{},nil,false}
    return stmt.cond,stmt.sourceOutlineWhile.invariants,stmt.body,true
}

// Actual lazy first-list source product read, retaining invariant
// Vector separately from native []Exp, in declared product order.
func ScopedSourceControlWhileReadChildren(stmt *While)(Exp,ScopedSourceControlWhileInvariants,*Seqn,bool){
    if !ScopedSourceControlWhileAdmitted(stmt){return nil,ScopedSourceControlWhileInvariants{},nil,false}
    children:=stmt.Children()
    if len(children)!=3{return nil,ScopedSourceControlWhileInvariants{},nil,false}
    cond,ok:=children[0].(Exp)
    if !ok||!scopedSourceOutlineLabelNode(cond)||cond!=stmt.cond{return nil,ScopedSourceControlWhileInvariants{},nil,false}
    invs,ok:=children[1].([]Exp)
    if !ok||!stmt.sourceOutlineWhile.invariants.matches(invs){return nil,ScopedSourceControlWhileInvariants{},nil,false}
    body,ok:=children[2].(*Seqn)
    if !ok||body!=stmt.body||!scopedSourceControlWhileBodyBound(body){return nil,ScopedSourceControlWhileInvariants{},nil,false}
    return cond,stmt.sourceOutlineWhile.invariants,body,true
}

// Actual changed While withChildren constructor mirror: first list
// cond, mapped invariant Vector, body; original metadata second list.
// Preserve only the exact selected source While owner. Neither outer
// source alias guarantees nor arbitrary invariant collection claims.
func ScopedSourceRebuildControlWhile(original *While,cond Exp,invariants ScopedSourceControlWhileInvariants,body *Seqn)(*While,bool){
    if !ScopedSourceControlWhileAdmitted(original)||!scopedSourceOutlineLabelNode(cond)||!invariants.known()||!scopedSourceControlWhileBodyBound(body){return nil,false}
    constructor:=RewritableObj.primaryConstructors(original)
    first:=[]any{cond,append([]Exp(nil),invariants.values...),body}
    second:=original.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position);info,iok:=second[1].(Info);trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{
        rv:=reflect.ValueOf(v);if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,second...)).(*While)
    if !ok||result==nil{return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    result.sourceOutlineWhile=&scopedSourceOutlineWhileOwner{result,result.cond,invariants,result.body}
    if !ScopedSourceControlWhileAdmitted(result){return nil,false}
    return result,true
}
