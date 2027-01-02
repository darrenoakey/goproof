// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected source equality for actual permission transform products.
// Original concrete first-list field order, metadata excluded.
package silver

import "reflect"

type sourcePermissionNodePair struct{a,b Node}
func sourcePermissionNodeProductAdmitted(n Node)bool{
    if !sourcePureFunctionNodeOwned(n){return false}
    switch x:=n.(type){
    case *BackendType:return sourceBackendTypeKnown(x)
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
        _,known:=sourceExplicitCollectionFields(n.(Exp));return known
    case *ForPerm:
        _,known:=sourceForPermFields(x);return known
    case *Forall,*Exists:
        q:=n.(QuantifiedExp)
        if ScopedSourceLibraryQuantifierMarked(q){_,known:=sourceLibraryQuantifierFields(q);return known}
        _,known:=sourceQuantifiedProductFields(q);return known
    case *Trigger:
        _,known:=scopedSourceTriggerProductFields(x);return known
    case *BackendFuncApp:_,k:=sourceBackendAppFields(x);return k
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){_,known:=ScopedSourceFuncAppListArgs(x);return known}
        _,known:=ScopedSourceFuncAppArgs(x);return known
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){return sourceInverseEmptyMapAppKnown(x)}
        _,_,known:=ScopedSourceDomainAppFields(x);return known
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){_,known:=sourcePredicateAccessListArgs(x);return known}
        _,known:=ScopedSourcePredicateAccessArgs(x);return known
    case *PredicateAccessPredicate:
        return ScopedSourcePredicateAccessPredicateAdmitted(x)
    case *FieldAccessPredicate:
        if !scopedSourceGoCallFixedOwned(x){return false}
        if ScopedSourceAccessPermissionMarked(x){_,known:=ScopedSourceAccessPermissionOption(x);return known}
        return true
    }
    return sourcePermissionFixedStrategyClass(n)
}
func sourcePermissionNodeProductEqual(a,b Node)(bool,bool){
    return sourcePermissionNodeEqual(a,b,make(map[sourcePermissionNodePair]bool))
}
func sourcePermissionNodeEqual(a,b Node,active map[sourcePermissionNodePair]bool)(bool,bool){
    if !sourcePermissionNodeProductAdmitted(a)||!sourcePermissionNodeProductAdmitted(b){return false,false}
    if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
    if a==b{return true,true}
    pair:=sourcePermissionNodePair{a,b}
    if active[pair]{return false,false}
    active[pair]=true;defer delete(active,pair)
    equal:=func(x,y Node)(bool,bool){return sourcePermissionNodeEqual(x,y,active)}
    equalExp:=func(x,y Exp)(bool,bool){return equal(x,y)}
    switch x:=a.(type){
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
        return sourceExplicitCollectionEqual(a.(Exp),b.(Exp),equalExp)
    case Type:
        return SourceTypeEqual(x,b.(Type))
    case *LocalVar:
        return SourceLocalVarEqual(x,b.(*LocalVar))
    case *LocalVarDecl:
        y:=b.(*LocalVarDecl)
        same,known:=SourceCauseStringEqual(x.Name(),y.Name())
        if !known||!same{return same,known}
        return SourceTypeEqual(x.Typ(),y.Typ())
    case *Field:
        return SourceFieldProductEqual(x,b.(*Field),SourceTypeEqual)
    case *IntLit:
        y:=b.(*IntLit)
        left,right:=x.I(),y.I()
        if left==nil||right==nil{return false,false}
        return left.Cmp(right)==0,true
    case *Result:
        return SourceTypeEqual(x.Typ(),b.(*Result).Typ())
    case *ForPerm:
        y:=b.(*ForPerm)
        u,uk:=sourceForPermFields(x);v,vk:=sourceForPermFields(y);if !uk||!vk{return false,false}
        same,k:=sourceParsedListEqual(u.vars,v.vars,equal);if !k||!same{return same,k}
        same,k=equal(u.resource,v.resource);if !k||!same{return same,k}
        return equal(u.body,v.body)
    case *Forall,*Exists:
        return ScopedSourceQuantifiedProductEqual(a.(QuantifiedExp),b.(QuantifiedExp),equal)
    case *Trigger:
        return ScopedSourceTriggerProductEqual(x,b.(*Trigger),equalExp)
    case *BackendFuncApp:return sourceBackendAppEqual(x,b.(*BackendFuncApp),equalExp)
    case *FuncApp:
        return ScopedSourceFuncAppEqual(x,b.(*FuncApp),equalExp)
    case *DomainFuncApp:
        y:=b.(*DomainFuncApp)
        if scopedSourceDomainAppMapNMarked(x)||scopedSourceDomainAppMapNMarked(y){
            if !sourceInverseEmptyMapAppKnown(x)||!sourceInverseEmptyMapAppKnown(y){return false,false}
            return sourceDomainAppMapNEqual(x,y,equalExp)
        }
        return ScopedSourceDomainAppEqual(x,y,equalExp)
    case *PredicateAccess:
        return ScopedSourcePredicateAccessEqual(x,b.(*PredicateAccess),equalExp)
    case *FieldAccessPredicate:
        return ScopedSourceFieldAccessPredicateEqual(x,b.(*FieldAccessPredicate),equalExp)
    case *PredicateAccessPredicate:
        y:=b.(*PredicateAccessPredicate)
        if !sourceAccessOptionPairAdmitted(x,y){return false,false}
        same,known:=equal(x.loc,y.loc)
        if !known||!same{return same,known}
        return sourceAccessPermissionProductEqual(x,y,equalExp)
    case *LabelledOld:
        y:=b.(*LabelledOld)
        same,known:=equal(x.Exp(),y.Exp())
        if !known||!same{return same,known}
        return SourceCauseStringEqual(x.OldLabel(),y.OldLabel())
    case *MagicWand:
        y:=b.(*MagicWand)
        same,known:=equal(x.Left(),y.Left())
        if !known||!same{return same,known}
        return equal(x.Right(),y.Right())
    case *Unfolding:
        y:=b.(*Unfolding)
        same,known:=equal(x.Acc(),y.Acc())
        if !known||!same{return same,known}
        return equal(x.Body(),y.Body())
    case *Applying:
        y:=b.(*Applying)
        same,known:=equal(x.Wand(),y.Wand())
        if !known||!same{return same,known}
        return equal(x.Body(),y.Body())
    }
    // Actual previously reviewed deferred fixed getter table. For
    // each product field, both getters are demanded only at its
    // source ordered equality comparison; no derived Typ/metadata.
    ag,ak:=ScopedSourceSelectedExpGetters(a)
    bg,bk:=ScopedSourceSelectedExpGetters(b)
    if !ak||!bk||len(ag)!=len(bg){return false,false}
    for i,get:=range ag{
        same,known:=equal(get(),bg[i]())
        if !known||!same{return same,known}
    }
    return true,true
}
