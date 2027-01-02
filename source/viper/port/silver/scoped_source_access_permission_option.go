// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala306–321 actual AccessPredicate first-list
// permExp Option and eager val perm=getOrElse(FullPerm).
package silver

import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type scopedSourceAccessPermissionOption struct{
    self AccessPredicate
    loc ResourceAccess
    option sourceoption.Option[Exp]
    derived Exp
    check *scopedSourceTriggerList[*ConsistencyError]
    checkKnown bool // actual owner check Lazy lock
}
func ScopedSourceAccessPermissionMarked(a AccessPredicate)bool{
    switch x:=a.(type){
    case *FieldAccessPredicate:return x!=nil&&x.sourcePermissionOption!=nil
    case *PredicateAccessPredicate:return x!=nil&&x.sourcePermissionOption!=nil
    }
    return false
}
func ScopedSourceAccessPermissionOption(a AccessPredicate)(sourceoption.Option[Exp],bool){
    var no sourceoption.Option[Exp]
    if !sourcePureFunctionNodeOwned(a){return no,false}
    var owner *scopedSourceAccessPermissionOption
    var native rt.Option[Exp]
    switch x:=a.(type){
    case *FieldAccessPredicate:owner=x.sourcePermissionOption;native=x.permExp
    case *PredicateAccessPredicate:owner=x.sourcePermissionOption;native=x.permExp
    default:return no,false
    }
    if owner==nil||owner.self!=a||!owner.option.Known()||owner.loc!=a.Loc()||owner.derived!=a.Perm()||
        !sourcePureFunctionNodeOwned(owner.loc)||!sourcePureFunctionNodeOwned(owner.derived){return no,false}
    v,defined:=native.Unpack()
    if defined!=owner.option.IsDefined(){return no,false}
    if defined{
        if !sourceTriggerPrefixBodyOwner(v)||owner.option.Get()!=v||owner.derived!=v{return no,false}
    }else{
        // Actual independent fresh FullPerm constructor default
        // when original Option is canonical None, not a Some rewrite.
        fallback,ok:=owner.derived.(*FullPerm)
        if !ok||fallback.Info()!=NoInfo||fallback.ErrT()!=NoTrafos{return no,false}
    }
    return owner.option,true
}
func sourceAccessPermissionNative(option sourceoption.Option[Exp])(rt.Option[Exp],bool){
    no:=rt.None[Exp]()
    if !option.Known(){return no,false}
    if option.IsEmpty(){return no,true}
    v:=option.Get()
    if !sourceTriggerPrefixBodyOwner(v){return no,false}
    return rt.Some(v),true
}
func ScopedSourceNewFieldAccessPredicateOption(loc *FieldAccess,option sourceoption.Option[Exp],pos Position,info Info,errT ErrorTrafo)(*FieldAccessPredicate,bool){
    if !sourcePureFunctionNodeOwned(loc){return nil,false}
    native,known:=sourceAccessPermissionNative(option)
    if !known{return nil,false}
    result:=NewFieldAccessPredicate(loc,native,pos,info,errT)
    result.sourcePermissionOption=&scopedSourceAccessPermissionOption{self:result,loc:loc,option:option,derived:result.perm}
    _,known=ScopedSourceAccessPermissionOption(result)
    return result,known
}
func ScopedSourceNewPredicateAccessPredicateOption(loc *PredicateAccess,option sourceoption.Option[Exp],pos Position,info Info,errT ErrorTrafo)(*PredicateAccessPredicate,bool){
    if sourcePredicateAccessListMarked(loc){
        if _,known:=sourcePredicateAccessListArgs(loc);!known{return nil,false}
    }else if _,known:=ScopedSourcePredicateAccessArgs(loc);!known{return nil,false}
    native,known:=sourceAccessPermissionNative(option)
    if !known{return nil,false}
    result:=NewPredicateAccessPredicate(loc,native,pos,info,errT)
    result.sourcePermissionOption=&scopedSourceAccessPermissionOption{self:result,loc:loc,option:option,derived:result.perm}
    _,known=ScopedSourceAccessPermissionOption(result)
    return result,known
}
func ScopedSourceNewPredicateAccessPredicateSome(loc *PredicateAccess,perm Exp,pos Position,info Info,errT ErrorTrafo)(*PredicateAccessPredicate,bool){
    if !sourceTriggerPrefixBodyOwner(perm){return nil,false}
    return ScopedSourceNewPredicateAccessPredicateOption(loc,sourceoption.Some[Exp](perm),pos,info,errT)
}

// Actual FieldAccessPredicate(Some(perm)) at selected Gobra producer sites.
func ScopedSourceNewFieldAccessPredicateSome(loc *FieldAccess,perm Exp,pos Position,info Info,errT ErrorTrafo)(*FieldAccessPredicate,bool){
    if !sourceTriggerPrefixBodyOwner(perm){return nil,false}
    return ScopedSourceNewFieldAccessPredicateOption(loc,sourceoption.Some[Exp](perm),pos,info,errT)
}
