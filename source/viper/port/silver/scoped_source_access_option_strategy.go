// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Actual selected AccessPredicate source first-list lower Option
// Strategy child map and original constructor mirror.
package silver

import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
func sourceAccessOptionMap(original sourceoption.Option[Exp],f func(Exp)(Exp,bool))(sourceoption.Option[Exp],bool){
    var no sourceoption.Option[Exp]
    if !original.Known()||f==nil{return no,false}
    if original.IsEmpty(){return sourceoption.None[Exp](),true}
    result,known:=f(original.Get())
    if !known||!sourceTriggerPrefixBodyOwner(result){return no,false}
    return sourceoption.Some[Exp](result),true
}
func sourceAccessOptionChildren(a AccessPredicate)(ResourceAccess,sourceoption.Option[Exp],bool){
    var no sourceoption.Option[Exp]
    original,known:=ScopedSourceAccessPermissionOption(a)
    if !known{return nil,no,false}
    slots:=a.Children()
    if len(slots)!=2{return nil,no,false}
    loc,ok:=slots[0].(ResourceAccess)
    if !ok||!sourcePureFunctionNodeOwned(loc)||loc!=a.Loc(){return nil,no,false}
    native,ok:=slots[1].(rt.Option[Exp])
    if !ok{return nil,no,false}
    value,defined:=native.Unpack()
    if defined!=original.IsDefined()||defined&&value!=original.Get(){return nil,no,false}
    return loc,original,true
}
func sourceAccessOptionChildrenEqual(a AccessPredicate,loc ResourceAccess,mapped sourceoption.Option[Exp],equal func(Exp,Exp)(bool,bool))(bool,bool){
    original,known:=ScopedSourceAccessPermissionOption(a)
    if !known{return false,false}
    fields:=a.Children()
    if len(fields)!=2{return false,false}
    oldLoc,ok:=fields[0].(ResourceAccess)
    if !ok||!sourcePureFunctionNodeOwned(oldLoc)||oldLoc!=a.Loc(){return false,false}
    same,known:=equal(oldLoc,loc)
    if !known||!same{return same,known}
    native,ok:=fields[1].(rt.Option[Exp]);if !ok{return false,false}
    value,defined:=native.Unpack()
    if defined!=original.IsDefined()||defined&&value!=original.Get(){return false,false}
    return sourceAccessOptionEqual(original,mapped,equal)
}
func sourceAccessOptionMirror(a AccessPredicate,constructor func([]any)any,loc ResourceAccess,option sourceoption.Option[Exp],second []any)(AccessPredicate,bool){
    if constructor==nil||!sourcePureFunctionNodeOwned(loc)||!scopedSourcePredicateMetadata(second){return nil,false}
    native,known:=sourceAccessPermissionNative(option)
    if !known{return nil,false}
    switch a.(type){
    case *FieldAccessPredicate:if _,ok:=loc.(*FieldAccess);!ok{return nil,false}
    case *PredicateAccessPredicate:
        p,ok:=loc.(*PredicateAccess);if !ok{return nil,false}
        if _,known:=ScopedSourcePredicateAccessArgs(p);!known{return nil,false}
    default:return nil,false
    }
    result,ok:=constructor(append([]any{loc,native},second...)).(AccessPredicate)
    if !ok||!sourcePureFunctionNodeOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    owner:=&scopedSourceAccessPermissionOption{self:result,loc:loc,option:option,derived:result.Perm()}
    switch x:=result.(type){
    case *FieldAccessPredicate:
        if _,ok:=a.(*FieldAccessPredicate);!ok{return nil,false}
        x.sourcePermissionOption=owner
    case *PredicateAccessPredicate:
        if _,ok:=a.(*PredicateAccessPredicate);!ok{return nil,false}
        x.sourcePermissionOption=owner
    default:return nil,false
    }
    _,known=ScopedSourceAccessPermissionOption(result)
    return result,known
}
func sourceAccessOptionWithMeta(a AccessPredicate,constructor func([]any)any,second []any)(AccessPredicate,bool){
    loc,option,known:=sourceAccessOptionChildren(a)
    if !known{return nil,false}
    return sourceAccessOptionMirror(a,constructor,loc,option,second)
}
func sourceAccessOptionTransform(a AccessPredicate,rewrite func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(AccessPredicate,bool){
    loc,option,known:=sourceAccessOptionChildren(a)
    if !known{return nil,false}
    next,known:=rewrite(loc)
    if !known{return nil,false}
    mappedLoc,ok:=next.(ResourceAccess)
    if !ok{return nil,false}
    mapped,known:=sourceAccessOptionMap(option,rewrite)
    if !known{return nil,false}
    same,known:=sourceAccessOptionChildrenEqual(a,mappedLoc,mapped,equal)
    if !known{return nil,false}
    if same{return a,true}
    constructor:=RewritableObj.primaryConstructors(a)
    return sourceAccessOptionMirror(a,constructor,mappedLoc,mapped,a.GetMetadata())
}

// Actual marked source unmatched product shared by external Strategy
// callers. Each caller supplies its own recursive rule/context and
// equality, preserving actual loc/Option order and changed constructor.
func ScopedSourceRewriteLowerAccessChildren(a AccessPredicate,rewrite func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(AccessPredicate,bool){
    if !ScopedSourceAccessPermissionMarked(a)||rewrite==nil||equal==nil{return nil,false}
    return sourceAccessOptionTransform(a,rewrite,equal)
}
