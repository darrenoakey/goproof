// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver PredicateAccess first-list args THEN name,
// PredicateAccessPredicate loc THEN Option, and real Rewritable mirror.
package silver

import (
    "reflect"
    "gobra-direct/viper/rt"
)
func scopedSourcePredicateVectorSlot(x *PredicateAccess,slot any)(ScopedSourceFuncAppVector,bool){
    raw,ok:=slot.([]Exp)
    if !ok||!x.sourcePredicateArgs.known()||len(raw)!=len(x.args2)||len(raw)!=len(x.sourcePredicateArgs.values){return ScopedSourceFuncAppVector{},false}
    if reflect.ValueOf(raw).Pointer()!=reflect.ValueOf(x.args2).Pointer(){return ScopedSourceFuncAppVector{},false}
    return x.sourcePredicateArgs,true
}
func ScopedSourcePredicateAccessReadChildren(x *PredicateAccess)(ScopedSourceFuncAppVector,string,bool){
    if !scopedSourceGoCallFixedOwned(x){return ScopedSourceFuncAppVector{},"",false}
    children:=x.Children()
    if len(children)!=2{return ScopedSourceFuncAppVector{},"",false}
    args,known:=scopedSourcePredicateVectorSlot(x,children[0])
    if !known{return ScopedSourceFuncAppVector{},"",false}
    name,ok:=children[1].(string)
    if !ok||name!=x.PredicateName(){return ScopedSourceFuncAppVector{},"",false}
    _,known=ScopedSourcePredicateAccessArgs(x)
    return args,name,known
}
func ScopedSourcePredicateAccessEqual(x,y *PredicateAccess,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if sourcePredicateAccessListMarked(x)||sourcePredicateAccessListMarked(y){return sourcePredicateAccessListEqual(x,y,equal)}
    a,ak:=ScopedSourcePredicateAccessArgs(x)
    b,bk:=ScopedSourcePredicateAccessArgs(y)
    if !ak||!bk{return false,false}
    if x==y{return true,true}
    same,known:=a.Equal(b,equal)
    if !same||!known{return same,known}
    return SourceCauseStringEqual(x.PredicateName(),y.PredicateName())
}
func ScopedSourcePredicateAccessChildrenEqual(x *PredicateAccess,mapped ScopedSourceFuncAppVector,name string,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceGoCallFixedOwned(x){return false,false}
    originals:=x.Children()
    if len(originals)!=2{return false,false}
    old,known:=scopedSourcePredicateVectorSlot(x,originals[0])
    if !known{return false,false}
    same,known:=old.Equal(mapped,equal)
    if !same||!known{return same,known}
    oldName,ok:=originals[1].(string)
    if !ok{return false,false}
    return SourceCauseStringEqual(oldName,name)
}
// Actual primary constructor mirror then metadata second list.
func ScopedSourceRebuildPredicateAccess(x *PredicateAccess,args ScopedSourceFuncAppVector,name string)(*PredicateAccess,bool){
    if !scopedSourceGoCallFixedOwned(x)||!args.known(){return nil,false}
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{append([]Exp(nil),args.values...),name}
    second:=x.GetMetadata()
    if !scopedSourcePredicateMetadata(second){return nil,false}
    result,ok:=constructor(append(first,second...)).(*PredicateAccess)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    result.sourcePredicateArgs=args
    _,known:=ScopedSourcePredicateAccessArgs(result)
    return result,known
}
func scopedSourcePredicateMetadata(second []any)bool{
    if len(second)!=3{return false}
    pos,pok:=second[0].(Position);info,iok:=second[1].(Info);trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return false}
    for _,m:=range []any{pos,info,trafo}{
        pointer:=reflect.ValueOf(m)
        if pointer.Kind()==reflect.Pointer&&pointer.IsNil(){return false}
    }
    return true
}
func ScopedSourcePredicateAccessPredicateAdmitted(x *PredicateAccessPredicate)bool{
    if !scopedSourceGoCallFixedOwned(x){return false}
    var known bool
    if sourcePredicateAccessListMarked(x.loc){_,known=sourcePredicateAccessListArgs(x.loc)}else{_,known=ScopedSourcePredicateAccessArgs(x.loc)}
    if !known{return false}
    if ScopedSourceAccessPermissionMarked(x){_,known=ScopedSourceAccessPermissionOption(x)}
    return known
}
func ScopedSourcePredicateAccessPredicateReadChildren(x *PredicateAccessPredicate)(*PredicateAccess,rt.Option[Exp],bool){
    no:=rt.None[Exp]()
    if !ScopedSourcePredicateAccessPredicateAdmitted(x){return nil,no,false}
    children:=x.Children()
    if len(children)!=2{return nil,no,false}
    loc,ok:=children[0].(*PredicateAccess)
    if !ok||loc!=x.loc{return nil,no,false}
    perm,ok:=children[1].(rt.Option[Exp])
    if !ok{return nil,no,false}
    got,defined:=perm.Unpack();original,oldDefined:=x.PermExp().Unpack()
    if defined!=oldDefined||defined&&(!scopedSourceGoCallFixedOwned(got)||got!=original){return nil,no,false}
    return loc,perm,true
}
func ScopedSourceRebuildPredicateAccessPredicate(x *PredicateAccessPredicate,loc *PredicateAccess,perm rt.Option[Exp])(*PredicateAccessPredicate,bool){
    if ScopedSourceAccessPermissionMarked(x){return nil,false}
    if !ScopedSourcePredicateAccessPredicateAdmitted(x){return nil,false}
    if _,known:=ScopedSourcePredicateAccessArgs(loc);!known{return nil,false}
    if got,defined:=perm.Unpack();defined&&!scopedSourceGoCallFixedOwned(got){return nil,false}
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{loc,perm}
    second:=x.GetMetadata()
    if !scopedSourcePredicateMetadata(second){return nil,false}
    result,ok:=constructor(append(first,second...)).(*PredicateAccessPredicate)
    if !ok||!ScopedSourcePredicateAccessPredicateAdmitted(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    return result,true
}
