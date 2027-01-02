// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala29–47 actual two selected extractors.
// Each successful Option contains its own fresh tuple.
package silver

import "gobra-direct/viper/deps/sourceoption"

type scopedSourceQuantifiedPermissionImplies struct{
    forall *Forall
    implies *Implies
}
type scopedSourceQuantifiedPermissionMatch struct{
    forall *Forall
    condition Exp
    access AccessPredicate
}
func sourceQuantifiedPermissionImplies(q *Forall)(sourceoption.Option[*scopedSourceQuantifiedPermissionImplies],bool){
    no:=sourceoption.None[*scopedSourceQuantifiedPermissionImplies]()
    if q==nil{return no,true}
    if ScopedSourceLibraryQuantifierMarked(q){
        if _,known:=sourceLibraryQuantifierFields(q);!known{return no,false}
    }else if _,known:=scopedSourceLowerQuantifierFields(q);!known{return no,false}
    body:=q.Exp()
    if !sourceTriggerPrefixBodyOwner(body){return no,false}
    expr,matched:=body.(*Implies)
    if !matched{
        // Original second extractor captures expr before constructing
        // BoolLit(true) with original metadata, then fresh Implies
        // with independently repeated original metadata getters.
        expr=NewImplies(BoolLitObj.Apply(true,q.Pos(),q.Info(),q.ErrT()),body,q.Pos(),q.Info(),q.ErrT())
    }
    return sourceoption.Some(&scopedSourceQuantifiedPermissionImplies{q,expr}),true
}
func sourceQuantifiedPermissionMatch(q *Forall)(sourceoption.Option[*scopedSourceQuantifiedPermissionMatch],bool){
    no:=sourceoption.None[*scopedSourceQuantifiedPermissionMatch]()
    source,known:=sourceQuantifiedPermissionImplies(q)
    if !known{return no,false}
    if source.IsEmpty(){return no,true}
    pair:=source.Get()
    // Original stable identifier in SourceQuantifiedPermissionAssertion
    // is the very same retained forall reference, not arbitrary equality.
    if pair.forall!=q{return no,false}
    imply:=pair.implies
    if !sourcePureFunctionNodeOwned(imply){return no,false}
    // Actual Implies extractor captures both original operands before
    // type pattern. This is only the selected class match, not traversal.
    condition,res:=imply.Left(),imply.Right()
    if !sourceTriggerPrefixBodyOwner(condition)||!sourceTriggerPrefixBodyOwner(res){return no,false}
    switch access:=res.(type){
    case *FieldAccessPredicate:
        return sourceoption.Some(&scopedSourceQuantifiedPermissionMatch{q,condition,access}),true
    case *PredicateAccessPredicate:
        return sourceoption.Some(&scopedSourceQuantifiedPermissionMatch{q,condition,access}),true
    case *MagicWand:
        return sourceoption.Some(&scopedSourceQuantifiedPermissionMatch{q,condition,access}),true
    // Concrete selected non-access products. Unclassified runtime
    // families remain technically unknown, not a fabricated None.
    case *TrueLit,*FalseLit,*LocalVar,*And,*Or,*Implies,*CondExp,*FuncApp,*DomainFuncApp,*Forall,*Exists,*Not,*EqCmp,*NeCmp,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*FieldAccess,*PredicateAccess,*Let,*Old,*LabelledOld:
        return no,true
    }
    return no,false
}
