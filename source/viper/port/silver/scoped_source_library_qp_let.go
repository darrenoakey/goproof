// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// QuantifiedPermissions.scala265–284 actual selected List Let branch.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceLibraryQPLet(q *Forall,fields *scopedSourceLibraryQuantifierOwner,cond Exp,lt *Let,active map[Exp]bool)(sourcewriterlist.List[*Forall],bool){
 var no sourcewriterlist.List[*Forall]
 v,e,bod:=lt.Variable(),lt.Exp(),lt.Body()
 if !sourcePermissionNodeProductAdmitted(v)||!sourcePermissionNodeProductAdmitted(e)||!sourcePermissionNodeProductAdmitted(bod){return no,false}
 // Original standalone non-attachMeta Forall, then full recursive
 // desugared source List before the result map.
 without,known:=ScopedSourceNewLibraryForall(fields.vars.list,fields.triggers.list,bod,q.Pos(),q.Info(),NoTrafos);if !known{return no,false}
 result,known:=sourceLibraryQPDoDesugar(without,active);if !known{return no,false}
 return sourcewriterlist.MapQualified(result,func(q *Forall)(*Forall,bool){
    matched,known:=sourceQuantifiedPermissionImplies(q);if !known{return nil,false}
    if matched.IsDefined(){
        pair:=matched.Get();iqp:=pair.forall
        icond,irhs:=pair.implies.Left(),pair.implies.Right()
        pure,known:=sourceQuantifiedPure(irhs);if !known{return nil,false}
        if !pure{
            original,known:=sourceLibraryQuantifierFields(iqp);if !known||!original.vars.list.Known()||!original.triggers.list.Known(){return nil,false}
            mapped,known:=sourcewriterlist.MapQualified(original.triggers.list,func(t *Trigger)(*Trigger,bool){
                replacement,known:=sourcePermissionReplace(t,v.LocalVar(),e);if !known{return nil,false}
                result,ok:=replacement.(*Trigger);if !ok{return nil,false}
                _,known=ScopedSourceLibraryTriggerTerms(result)
                return result,known
            })
            if !known{return nil,false}
            combined:=*original;combined.triggers=SourceDomainSeqList(mapped)
            let:=NewLet(v,e,icond,lt.Pos(),lt.Info(),lt.ErrT())
            newCond:=NewAnd(cond,let,lt.Pos(),lt.Info(),lt.ErrT())
            rewritten,known:=sourcePermissionReplace(irhs,v.LocalVar(),e);if !known{return nil,false}
            rhs,ok:=rewritten.(Exp);if !ok{return nil,false}
            body:=NewImplies(newCond,rhs,iqp.Pos(),iqp.Info(),iqp.ErrT())
            return sourceLibraryQPAttachMeta(&combined,body,iqp.Pos(),iqp.Info(),iqp.ErrT())
        }
    }
    // Independent original explicit Forall(...,Implies) extractor
    // for pure parts, no implicit implication synthesis.
    original,known:=sourceLibraryQuantifierFields(q);if !known||!original.vars.list.Known()||!original.triggers.list.Known(){return nil,false}
    imply,ok:=original.body.(*Implies);if !ok{panic(rt.NewMatchError(q))}
    icond,ibod:=imply.Left(),imply.Right()
    inner:=NewImplies(icond,ibod,lt.Pos(),lt.Info(),NoTrafos)
    let:=NewLet(v,e,inner,lt.Pos(),lt.Info(),lt.ErrT())
    body:=NewImplies(cond,let,lt.Pos(),lt.Info(),lt.ErrT())
    return sourceLibraryQPAttachMeta(original,body,q.Pos(),q.Info(),NoTrafos)
 })
}
