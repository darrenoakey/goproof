// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala265–284 actual Let desugaring, selected
// original lower Vector trigger receiver and source recursive List.
package silver

import(
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
func sourcePermissionDesugarLet(source *Forall,fields scopedSourceQuantifierProductFields,cond Exp,lt *Let,active map[Exp]bool)(*scopedSourceTriggerList[*Forall],bool){
    v,e,bod:=lt.Variable(),lt.Exp(),lt.Body()
    if !sourcePermissionNodeProductAdmitted(v)||!sourcePermissionNodeProductAdmitted(e)||!sourcePermissionNodeProductAdmitted(bod){return nil,false}
    // Actual first standalone Forall without attachMeta, default
    // NoTrafos; recurse before mapping the full result Seq.
    without,known:=sourcePermissionNewForall(fields,bod,source.Pos(),source.Info(),NoTrafos)
    if !known{return nil,false}
    desugared,known:=sourcePermissionDoDesugar(without,active)
    if !known{return nil,false}
    return sourceTriggerListMap(desugared,func(q *Forall)(*Forall,bool){
        matched,known:=sourceQuantifiedPermissionImplies(q)
        if !known{return nil,false}
        if matched.IsDefined(){
            pair:=matched.Get()
            iqp:=pair.forall
            icond,irhs:=pair.implies.Left(),pair.implies.Right()
            pure,known:=sourceQuantifiedPure(irhs)
            if !known{return nil,false}
            if !pure{
                original,known:=sourceQuantifiedProductFields(iqp)
                if !known||original.listMarked{return nil,false}
                // Actual iqp.variables then iqp.triggers.map(t =>
                // t.replace(v.localVar,e)), fresh localVar getter
                // inside EACH real trigger callback.
                mapped,known:=sourcewritervec.Map(original.triggers.lower,func(t *Trigger)(*Trigger,bool){
                    replacement,known:=sourcePermissionReplace(t,v.LocalVar(),e)
                    if !known{return nil,false}
                    result,ok:=replacement.(*Trigger)
                    if !ok{return nil,false}
                    _,known=ScopedSourceExplicitTriggerTerms(result)
                    return result,known
                })
                if !known{return nil,false}
                original.triggers,known=ScopedSourceQuantifierTriggerFromLower(mapped)
                if !known{return nil,false}
                // Keep the real Let in condition. Each original
                // metadata tuple is demanded at its own constructor.
                let:=NewLet(v,e,icond,lt.Pos(),lt.Info(),lt.ErrT())
                newCond:=NewAnd(cond,let,lt.Pos(),lt.Info(),lt.ErrT())
                rewritten,known:=sourcePermissionReplace(irhs,v.LocalVar(),e)
                if !known{return nil,false}
                rhs,ok:=rewritten.(Exp);if !ok{return nil,false}
                body:=NewImplies(newCond,rhs,iqp.Pos(),iqp.Info(),iqp.ErrT())
                return sourcePermissionAttachMeta(original,body,iqp.Pos(),iqp.Info(),iqp.ErrT())
            }
        }
        // Actual second independent explicit Forall(..., Implies)
        // extractor; no implicit implication synthesis on this arm.
        original,known:=sourceQuantifiedProductFields(q)
        if !known||original.listMarked{return nil,false}
        imply,ok:=original.body.(*Implies)
        if !ok{panic(rt.NewMatchError(q))}
        icond,ibod:=imply.Left(),imply.Right()
        inner:=NewImplies(icond,ibod,lt.Pos(),lt.Info(),NoTrafos)
        let:=NewLet(v,e,inner,lt.Pos(),lt.Info(),lt.ErrT())
        body:=NewImplies(cond,let,lt.Pos(),lt.Info(),lt.ErrT())
        return sourcePermissionAttachMeta(original,body,q.Pos(),q.Info(),NoTrafos)
    })
}
