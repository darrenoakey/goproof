// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Actual Strategy.scala selected original quantifier first-list
// recursive map and Rewritable.withChildren ordered structural equality.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceQuantifiedProductMap(fields scopedSourceQuantifierProductFields,rewrite func(Node)(Node,bool))(scopedSourceQuantifierProductFields,bool){
    var no scopedSourceQuantifierProductFields
    if rewrite==nil{return no,false}
    variables,known:=sourcewritervec.Map(fields.variables.lower,func(v *LocalVarDecl)(*LocalVarDecl,bool){
        n,known:=rewrite(v)
        if !known{return nil,false}
        d,ok:=n.(*LocalVarDecl)
        return d,ok&&sourcePureFunctionNodeOwned(d)
    })
    if !known{return no,false}
    result:=scopedSourceQuantifierProductFields{listMarked:fields.listMarked}
    result.variables,known=ScopedSourceQuantifierDeclFromLower(variables)
    if !known{return no,false}
    trigger:=func(t *Trigger)(*Trigger,bool){
        n,known:=rewrite(t)
        if !known{return nil,false}
        mapped,ok:=n.(*Trigger)
        if !ok{return nil,false}
        _,known=scopedSourceTriggerProductFields(mapped)
        return mapped,known
    }
    if fields.listMarked{
        result.list,known=sourceTriggerListMap(fields.list,trigger)
    }else{
        mapped,k:=sourcewritervec.Map(fields.triggers.lower,trigger)
        if !k{return no,false}
        result.triggers,known=ScopedSourceQuantifierTriggerFromLower(mapped)
    }
    if !known{return no,false}
    body,known:=rewrite(fields.body)
    if !known{return no,false}
    var ok bool
    result.body,ok=body.(Exp)
    return result,ok&&sourceTriggerPrefixBodyOwner(result.body)
}
func sourceQuantifiedProductRebuildOriginal(q QuantifiedExp,mapped scopedSourceQuantifierProductFields)(QuantifiedExp,bool){
    original,known:=sourceQuantifiedProductFields(q)
    if !known||original.listMarked||mapped.listMarked||!mapped.variables.lowerMarked||!mapped.triggers.lowerMarked||
        !sourcewritervec.SameCanonical(mapped.variables.lower,mapped.triggers.lower){return nil,false}
    if !sourceTriggerPrefixBodyOwner(mapped.body){return nil,false}
    constructor:=RewritableObj.primaryConstructors(q)
    first:=[]any{mapped.variables.values,mapped.triggers.values,mapped.body}
    second:=q.GetMetadata()
    if len(second)!=3{return nil,false}
    for _,v:=range second{
        if v==nil{return nil,false}
        r:=reflect.ValueOf(v)
        if r.Kind()==reflect.Pointer&&r.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,second...)).(QuantifiedExp)
    if !ok||!sourcePureFunctionNodeOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    at,ak:=sourceQuantifiedProductTag(q);bt,bk:=sourceQuantifiedProductTag(result)
    if !ak||!bk||at!=bt{return nil,false}
    scope,known:=sourceQuantifiedScope(mapped.variables,result)
    if !known{return nil,false}
    owner:=&scopedSourceQuantifierVectors{owner:result,variables:mapped.variables,triggers:mapped.triggers,scope:scope}
    switch x:=result.(type){
    case *Forall:x.sourceQuantifierVectors=owner
    case *Exists:x.sourceQuantifierVectors=owner
    default:return nil,false
    }
    _,known=sourceQuantifiedProductFields(result)
    return result,known
}
func ScopedSourceRewriteQuantifierChildren(q QuantifiedExp,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(QuantifiedExp,bool){
    if ScopedSourceLibraryQuantifierMarked(q){return sourceLibraryRewriteQuantifier(q,rewrite,equal)}
    original,known:=sourceQuantifiedProductReadChildren(q)
    if !known{return nil,false}
    mapped,known:=sourceQuantifiedProductMap(original,rewrite)
    if !known{return nil,false}
    same,known:=sourceQuantifiedProductChildrenEqual(q,mapped,equal)
    if !known{return nil,false}
    if same{return q,true}
    // Changed List product gets its own actual rewritten owner,
    // never the old generated group/candidate proof.
    if original.listMarked{return sourceQuantifiedProductRebuildList(q,mapped)}
    return sourceQuantifiedProductRebuildOriginal(q,mapped)
}
