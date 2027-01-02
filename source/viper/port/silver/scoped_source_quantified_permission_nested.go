// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala247–264 actual nested source assertion,
// selected source outer lower Vector and nested explicit or generated
// trigger receiver. Ast.scala303–310 stable NoTrafos cases only.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

func sourcePermissionTrafoClass(t ErrorTrafo)(bool,bool){
    switch x:=t.(type){
    case *NoTrafosT:return x==NoTrafos,x==NoTrafos
    case *Trafos:return false,x!=nil
    case *ErrTrafo:return false,x!=nil
    case *ReTrafo:return false,x!=nil
    case *NodeTrafo:return false,x!=nil
    }
    return false,false
}
func sourcePermissionTrafoPair(a,b ErrorTrafo)(ErrorTrafo,bool){
    empty,known:=sourcePermissionTrafoClass(a)
    if !known{return nil,false}
    if empty{
        _,known:=sourcePermissionTrafoClass(b)
        return b,known
    }
    empty,known=sourcePermissionTrafoClass(b)
    if !known{return nil,false}
    if empty{return a,true}
    // Source '+' demands actual transformation Lists/Option;
    // nonempty pair ownership remains independent, not native fallback.
    return nil,false
}
func sourcePermissionCrossTrigger(t,s *Trigger)(*Trigger,bool){
    terms,known:=ScopedSourceExplicitTriggerTerms(t)
    if !known{return nil,false}
    if sourceGeneratedTriggerMarked(s){
        suffix,known:=sourceGeneratedTriggerTerms(s)
        if !known{return nil,false}
        combined,known:=sourcewritervec.AppendIterableResult(terms,sourceTriggerListValues(suffix))
        if !known{return nil,false}
        terms=combined
    }else{
        suffix,known:=ScopedSourceExplicitTriggerTerms(s)
        if !known{return nil,false}
        combined,known:=sourcewritervec.Concat(terms,suffix)
        if !known{return nil,false}
        terms=combined
    }
    // Actual Trigger(t.exps ++ s.exps)(t.pos, MakeInfoPair(t.info,s.info),
    // MakeTrafoPair(t.errT,s.errT)) metadata demand in source order.
    pos:=t.Pos()
    info,known:=sourcePermissionInfoPair(t.Info(),s.Info())
    if !known{return nil,false}
    trafo,known:=sourcePermissionTrafoPair(t.ErrT(),s.ErrT())
    if !known{return nil,false}
    return ScopedSourceNewExplicitTrigger(terms,pos,info,trafo)
}
func sourcePermissionCrossTriggers(outer ScopedSourceQuantifierTriggerVector,nested scopedSourceQuantifierProductFields)(ScopedSourceQuantifierTriggerVector,bool){
    var no ScopedSourceQuantifierTriggerVector
    if !outer.lowerMarked||!outer.lower.Known(){return no,false}
    var values []*Trigger
    for i:=0;i<outer.lower.Len();i++{
        t:=outer.lower.At(i)
        // Actual per-outer callback nestedTriggers.map completed
        // before the next outer flatMap element.
        create:=func(s *Trigger)(*Trigger,bool){return sourcePermissionCrossTrigger(t,s)}
        if nested.listMarked{
            result,known:=sourceTriggerListMap(nested.list,create)
            if !known{return no,false}
            values=append(values,sourceTriggerListValues(result)...)
        }else{
            result,known:=sourcewritervec.Map(nested.triggers.lower,create)
            if !known{return no,false}
            values=append(values,result.Values()...)
        }
        if len(values)>32{return no,false}
    }
    result,known:=sourcewritervec.BuildFrom(outer.lower,values)
    if !known{return no,false}
    return ScopedSourceQuantifierTriggerFromLower(result)
}
func sourcePermissionDesugarNested(source *Forall,fields scopedSourceQuantifierProductFields,cond Exp,nested *Forall,active map[Exp]bool)(*scopedSourceTriggerList[*Forall],bool){
    // Actual nested SourceQuantifiedPermissionAssertion extractor,
    // no nested rhs purity guard in this branch.
    matched,known:=sourceQuantifiedPermissionImplies(nested)
    if !known||matched.IsEmpty(){return nil,false}
    pair:=matched.Get()
    nestedCond,nestedRhs:=pair.implies.Left(),pair.implies.Right()
    if !sourceTriggerPrefixBodyOwner(nestedCond)||!sourceTriggerPrefixBodyOwner(nestedRhs){return nil,false}
    original,known:=sourceQuantifiedProductFields(nested)
    if !known{return nil,false}
    nestedVars:=original.variables
    triggerFields:=original
    empty:=false
    if original.listMarked{empty=original.list==nil}else{empty=original.triggers.lower.Len()==0}
    if empty{
        withTriggers,known:=ScopedSourceLowerQuantifierAutoTrigger(nested)
        if !known{return nil,false}
        triggerFields,known=sourceQuantifiedProductFields(withTriggers)
        if !known{return nil,false}
    }else{
        // Independent original nested.triggers getter in else.
        triggerFields,known=sourceQuantifiedProductFields(nested)
        if !known{return nil,false}
    }
    combinedTriggers,known:=sourcePermissionCrossTriggers(fields.triggers,triggerFields)
    if !known{return nil,false}
    newCond,known:=sourcePermissionAndWithInfo(cond,nestedCond,cond.Pos(),cond.Info(),nestedCond.Info())
    if !known{return nil,false}
    vars,known:=sourcewritervec.Concat(fields.variables.lower,nestedVars.lower)
    if !known{return nil,false}
    combinedVars,known:=ScopedSourceQuantifierDeclFromLower(vars)
    if !known{return nil,false}
    fields.variables=combinedVars
    fields.triggers=combinedTriggers
    body:=NewImplies(newCond,nestedRhs,nested.Pos(),nested.Info(),nested.ErrT())
    pos:=source.Pos()
    info,known:=sourcePermissionInfoPair(source.Info(),nested.Info())
    if !known{return nil,false}
    trafo,known:=sourcePermissionTrafoPair(source.ErrT(),nested.ErrT())
    if !known{return nil,false}
    result,known:=sourcePermissionAttachMeta(fields,body,pos,info,trafo)
    if !known{return nil,false}
    return sourcePermissionDoDesugar(result,active)
}
