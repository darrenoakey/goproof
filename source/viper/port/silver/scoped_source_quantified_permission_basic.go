// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala184–245,287–294 actual selected
// doDesugarSourceQuantifiedPermissionSyntax structural branches.
package silver

func sourcePermissionNewForall(fields scopedSourceQuantifierProductFields,body Exp,pos Position,info Info,errT ErrorTrafo)(*Forall,bool){
    if fields.listMarked||!fields.variables.lowerMarked||!fields.triggers.lowerMarked||!sourceTriggerPrefixBodyOwner(body){return nil,false}
    result:=ScopedSourceNewQuantifierForall(fields.variables.values,fields.triggers.values,body,pos,info,errT,fields.variables,fields.triggers)
    _,known:=sourceQuantifiedProductFields(result)
    return result,known
}
func sourcePermissionAttachMeta(fields scopedSourceQuantifierProductFields,body Exp,pos Position,info Info,errT ErrorTrafo)(*Forall,bool){
    // Actual partially applied Forall first-list fields captured once;
    // attachMeta invokes createForall twice with that same body/Seq.
    first,known:=sourcePermissionNewForall(fields,body,pos,info,errT)
    if !known{return nil,false}
    finalInfo,known:=scopedSourceQuantifiedAttachMetaInfo(first,info)
    if !known{return nil,false}
    return sourcePermissionNewForall(fields,body,pos,finalInfo,errT)
}
func sourcePermissionAttachMetaDefault(source *Forall,fields scopedSourceQuantifierProductFields,body Exp)(*Forall,bool){
    // Source defaults are independent original Pos then Info, NoTrafos.
    return sourcePermissionAttachMeta(fields,body,source.Pos(),source.Info(),NoTrafos)
}
func sourcePermissionInfoPair(a,b Info)(Info,bool){
    if !sourceAnnotationInfoAdmitted(a)||!sourceAnnotationInfoAdmitted(b){return nil,false}
    return sourceAnnotationMakePair(a,b),true
}
func sourcePermissionAndWithInfo(left,right Exp,pos Position,a,b Info)(*And,bool){
    info,known:=sourcePermissionInfoPair(a,b)
    if !known{return nil,false}
    return NewAnd(left,right,pos,info,NoTrafos),true
}
func sourcePermissionDoDesugar(source *Forall,active map[Exp]bool)(*scopedSourceTriggerList[*Forall],bool){
    if _,known:=scopedSourceLowerQuantifierFields(source);!known{return nil,false}
    matched,known:=sourceQuantifiedPermissionImplies(source)
    if !known{return nil,false}
    if matched.IsEmpty(){return sourceTriggerListCons(source,nil),true}
    pair:=matched.Get()
    cond,rhs:=pair.implies.Left(),pair.implies.Right()
    if !sourceTriggerPrefixBodyOwner(cond)||!sourceTriggerPrefixBodyOwner(rhs){return nil,false}
    pure,known:=sourceQuantifiedPure(rhs)
    if !known{return nil,false}
    if pure{return sourceTriggerListCons(source,nil),true}
    if active[rhs]{return nil,false}
    active[rhs]=true
    defer delete(active,rhs)
    // Actual variables/triggers getters after impure guard. Selected
    // lower original Vector family retained; generated List changes
    // require their own constructor witness.
    fields,known:=sourceQuantifiedProductFields(source)
    if !known||fields.listMarked{return nil,false}
    switch r:=rhs.(type){
    case *And:
        e0,e1:=r.Left(),r.Right()
        first,known:=sourcePermissionAttachMetaDefault(source,fields,NewImplies(cond,e0,rhs.Pos(),rhs.Info(),NoTrafos))
        if !known{return nil,false}
        foralls0,known:=sourcePermissionDoDesugar(first,active)
        if !known{return nil,false}
        second,known:=sourcePermissionAttachMetaDefault(source,fields,NewImplies(cond,e1,rhs.Pos(),rhs.Info(),NoTrafos))
        if !known{return nil,false}
        foralls1,known:=sourcePermissionDoDesugar(second,active)
        if !known{return nil,false}
        return sourceTriggerListConcat(foralls0,foralls1),true
    case *Implies:
        e0,e1:=r.Left(),r.Right()
        nextCond,known:=sourcePermissionAndWithInfo(cond,e0,cond.Pos(),cond.Info(),e0.Info())
        if !known{return nil,false}
        next,known:=sourcePermissionAttachMetaDefault(source,fields,NewImplies(nextCond,e1,rhs.Pos(),rhs.Info(),NoTrafos))
        if !known{return nil,false}
        return sourcePermissionDoDesugar(next,active)
    case *CondExp:
        b,e0,e1:=r.Cond(),r.Thn(),r.Els()
        cond0,known:=sourcePermissionAndWithInfo(cond,b,cond.Pos(),cond.Info(),b.Info())
        if !known{return nil,false}
        cond1,known:=sourcePermissionAndWithInfo(cond,NewNot(b,b.Pos(),b.Info(),NoTrafos),cond.Pos(),cond.Info(),b.Info())
        if !known{return nil,false}
        first,known:=sourcePermissionAttachMetaDefault(source,fields,NewImplies(cond0,e0,rhs.Pos(),rhs.Info(),NoTrafos))
        if !known{return nil,false}
        foralls0,known:=sourcePermissionDoDesugar(first,active)
        if !known{return nil,false}
        second,known:=sourcePermissionAttachMetaDefault(source,fields,NewImplies(cond1,e1,rhs.Pos(),rhs.Info(),NoTrafos))
        if !known{return nil,false}
        foralls1,known:=sourcePermissionDoDesugar(second,active)
        if !known{return nil,false}
        return sourceTriggerListConcat(foralls0,foralls1),true
    case *Forall:
        return sourcePermissionDesugarNested(source,fields,cond,r,active)
    case *Let:
        return sourcePermissionDesugarLet(source,fields,cond,r,active)
    default:
        // Original RHS does not need further desugaring. Its actual
        // selected purity class was independently admitted above.
        return sourceTriggerListCons(source,nil),true
    }
}
