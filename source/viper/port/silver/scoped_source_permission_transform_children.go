// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected actual Strategy changed child operation for permission
// transforms; source owner maps and repeated withChildren comparison.
package silver

import(
    "reflect"
    "gobra-direct/viper/rt"
)
func sourcePermissionSlotProductEqual(a,b any)(bool,bool){
    if x,ok:=a.(Node);ok{
        y,ok:=b.(Node)
        if !ok{return false,false}
        return sourcePermissionNodeProductEqual(x,y)
    }
    return sourcePermissionFixedSlotEqual(a,b)
}
func sourcePermissionFixedMirrorFields(n Node,fields []any)bool{
    if !sourcePermissionFixedStrategyClass(n){return false}
    // These products cannot change in either selected expression rule.
    switch n.(type){
    case Type,*LocalVar,*LocalVarDecl,*Field,*IntLit,*Result,*TrueLit,*FalseLit,*NullLit,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm:
        return false
    }
    if _,ok:=n.(Exp);!ok{return false}
    for i,v:=range fields{
        switch n.(type){
        case *EmptySeq,*EmptySet,*EmptyMultiset,*EmptyMap:
            if _,ok:=v.(Type);!ok{return false};continue
        case *LabelledOld:
            if i==1{if _,ok:=v.(string);!ok{return false};continue}
        case *Let:
            if i==0{if _,ok:=v.(*LocalVarDecl);!ok{return false};continue}
        case *FieldAccess:
            if i==1{if _,ok:=v.(*Field);!ok{return false};continue}
        case *CurrentPerm:
            if _,ok:=v.(ResourceAccess);!ok{return false};continue
        case *Unfolding:
            if i==0{if _,ok:=v.(*PredicateAccessPredicate);!ok{return false};continue}
        case *Applying:
            if i==0{if _,ok:=v.(*MagicWand);!ok{return false};continue}
        }
        if _,ok:=v.(Exp);!ok{return false}
    }
    return true
}
func sourcePermissionFixedTransform(n Node,rewrite func(Node)(Node,bool))(Node,bool){
    original,known:=sourcePermissionFixedChildren(n)
    if !known||rewrite==nil{return nil,false}
    var mapped,tail *scopedSourceTriggerList[any]
    for _,v:=range original{
        value:=v
        if child,ok:=v.(Node);ok{
            next,known:=rewrite(child)
            if !known||!sourcePureFunctionNodeOwned(next){return nil,false}
            value=next
        }else if same,known:=sourcePermissionFixedSlotEqual(v,v);!known||!same{return nil,false}
        next:=sourceTriggerListCons[any](value,nil)
        if mapped==nil{mapped=next}else{tail.tail=next}
        tail=next
    }
    // Original repeated actual lazy Children and List equality.
    // Positive mapped List has only fresh cells, no shared tail path.
    native:=n.Children()
    if len(native)!=len(original){return nil,false}
    rest:=mapped
    same:=true
    for i,v:=range native{
        correspond,known:=sourcePermissionFixedSlotEqual(v,original[i])
        if !known||!correspond||rest==nil{return nil,false}
        same,known=sourcePermissionSlotProductEqual(v,rest.head)
        if !known{return nil,false}
        if !same{break}
        rest=rest.tail
    }
    if same{
        if rest!=nil{return nil,false}
        return n,true
    }
    first:=sourceTriggerListValues(mapped)
    if len(first)!=len(original)||!sourcePermissionFixedMirrorFields(n,first){return nil,false}
    constructor:=RewritableObj.primaryConstructors(n)
    metadata:=n.GetMetadata()
    if !scopedSourcePredicateMetadata(metadata){return nil,false}
    result,ok:=constructor(append(first,metadata...)).(Node)
    if !ok||!sourcePermissionNodeProductAdmitted(result)||reflect.TypeOf(result)!=reflect.TypeOf(n){return nil,false}
    if _,extra:=result.(HasExtraVars);extra{return nil,false}
    return result,true
}
func sourcePermissionAccessMappedEqual(n Node,originalLoc,mappedLoc Exp,original,mapped rt.Option[Exp],equal func(Exp,Exp)(bool,bool))(bool,bool){
    children:=n.Children()
    if len(children)!=2{return false,false}
    loc,ok:=children[0].(Exp)
    if !ok||!sourcePureFunctionNodeOwned(loc)||loc!=originalLoc{return false,false}
    same,known:=equal(loc,mappedLoc);if !known||!same{return same,known}
    perm,ok:=children[1].(rt.Option[Exp]);if !ok{return false,false}
    v,defined:=perm.Unpack();old,oldDefined:=original.Unpack()
    if defined!=oldDefined||defined&&v!=old{return false,false}
    return ScopedSourceExpOptionEqual(perm,mapped,equal)
}
func sourcePermissionTransformChildren(n Node,rewrite func(Node)(Node,bool))(Node,bool){
    if !sourcePermissionNodeProductAdmitted(n)||rewrite==nil{return nil,false}
    nextExp:=func(v Exp)(Exp,bool){
        next,known:=rewrite(v)
        if !known{return nil,false}
        out,ok:=next.(Exp);return out,ok
    }
    equalExp:=func(a,b Exp)(bool,bool){return sourcePermissionNodeProductEqual(a,b)}
    switch x:=n.(type){
    case *BackendType:if sourceBackendTypeRewriteSame(x){return x,true};return nil,false
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:return sourceExplicitCollectionTransform(n.(Exp),nextExp,equalExp)
    case *ForPerm:return sourceRewriteForPermChildren(x,rewrite,sourcePermissionNodeProductEqual)
    case *Forall,*Exists:
        return ScopedSourceRewriteQuantifierChildren(n.(QuantifiedExp),rewrite,sourcePermissionNodeProductEqual)
    case *Trigger:
        return ScopedSourceRewriteTriggerChildren(x,nextExp,equalExp)
    case *BackendFuncApp:return sourceBackendAppTransform(x,nextExp,equalExp)
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){return ScopedSourceRewriteFuncAppList(x,nextExp,equalExp)}
        name,args,known:=ScopedSourceFuncAppReadChildren(x)
        if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        same,known:=ScopedSourceFuncAppChildrenEqual(x,name,mapped,equalExp)
        if !known{return nil,false}
        if same{return x,true}
        return ScopedSourceRebuildFuncApp(x,name,mapped)
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){return sourceInverseMap0AppTransform(x,rewrite,nextExp,equalExp)}
        name,args,types,known:=ScopedSourceDomainAppReadChildren(x)
        if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        mappedTypes,known:=types.MapEmpty();if !known{return nil,false}
        same,known:=ScopedSourceDomainAppChildrenEqual(x,name,mapped,mappedTypes,equalExp)
        if !known{return nil,false}
        if same{return x,true}
        return ScopedSourceRebuildDomainApp(x,name,mapped,mappedTypes)
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){return sourcePredicateAccessListTransform(x,nextExp,equalExp)}
        args,name,known:=ScopedSourcePredicateAccessReadChildren(x)
        if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        same,known:=ScopedSourcePredicateAccessChildrenEqual(x,mapped,name,equalExp)
        if !known{return nil,false}
        if same{return x,true}
        return ScopedSourceRebuildPredicateAccess(x,mapped,name)
    case *FieldAccessPredicate:
        if ScopedSourceAccessPermissionMarked(x){return sourceAccessOptionTransform(x,nextExp,equalExp)}
        loc,perm,known:=ScopedSourceFieldAccessPredicateReadChildren(x)
        if !known{return nil,false}
        mappedLoc,known:=nextExp(loc);if !known{return nil,false}
        mappedPerm,known:=sourcePermissionMapOption(perm,nextExp);if !known{return nil,false}
        same,known:=sourcePermissionAccessMappedEqual(x,loc,mappedLoc,perm,mappedPerm,equalExp)
        if !known{return nil,false}
        if same{return x,true}
        field,ok:=mappedLoc.(*FieldAccess);if !ok{return nil,false}
        return ScopedSourceRebuildFieldAccessPredicate(x,field,mappedPerm)
    case *PredicateAccessPredicate:
        if ScopedSourceAccessPermissionMarked(x){return sourceAccessOptionTransform(x,nextExp,equalExp)}
        loc,perm,known:=ScopedSourcePredicateAccessPredicateReadChildren(x)
        if !known{return nil,false}
        mappedLoc,known:=nextExp(loc);if !known{return nil,false}
        mappedPerm,known:=sourcePermissionMapOption(perm,nextExp);if !known{return nil,false}
        same,known:=sourcePermissionAccessMappedEqual(x,loc,mappedLoc,perm,mappedPerm,equalExp)
        if !known{return nil,false}
        if same{return x,true}
        pred,ok:=mappedLoc.(*PredicateAccess);if !ok{return nil,false}
        return ScopedSourceRebuildPredicateAccessPredicate(x,pred,mappedPerm)
    default:
        return sourcePermissionFixedTransform(n,rewrite)
    }
}
