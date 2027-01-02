// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Expression.scala306–310, Strategy.scala507–557 and
// Rewritable.scala40–94; Scala 2.13.18 Option.scala618–632.
package silver

import (
    "reflect"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scalavalue"
)

// Actual retained Some/None branch, not the derived default permission.
// The concrete rt.Option carrier preserves the constructor discriminator;
// it does not witness the identity of a separately allocated source Some.
// Source value equality and product hashing do not require that identity.
func ScopedSourceExpOptionEqual(a,b rt.Option[Exp],equal func(Exp,Exp)(bool,bool))(bool,bool){
    av,aok:=a.Unpack()
    bv,bok:=b.Unpack()
    if aok!=bok{return false,true}
    if !aok{return true,true}
    if !scopedSourceGoCallFixedOwned(av)||!scopedSourceGoCallFixedOwned(bv)||equal==nil{return false,false}
    return equal(av,bv)
}
func ScopedSourceExpOptionHash(a rt.Option[Exp],hash func(Exp)(uint32,bool))(uint32,bool){
    v,ok:=a.Unpack()
    if !ok{return scalavalue.ScalaCaseClassValueHash("None")}
    if !scopedSourceGoCallFixedOwned(v)||hash==nil{return 0,false}
    h,known:=hash(v)
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Some",h)
}

// Actual source first-list fields: loc then permExp. No eager derived
// perm/Typ/Check demand. Callers provide separately admitted recursive
// Exp laws, rather than broad host equality or Option.HashCode.
func ScopedSourceFieldAccessPredicateEqual(a,b *FieldAccessPredicate,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceGoCallFixedOwned(a)||!scopedSourceGoCallFixedOwned(b)||!sourceAccessOptionPairAdmitted(a,b){return false,false}
    if a==b{return true,true}
    if equal==nil{return false,false}
    same,known:=equal(a.loc,b.loc)
    if !same||!known{return same,known}
    return sourceAccessPermissionProductEqual(a,b,equal)
}
func ScopedSourceFieldAccessPredicateHash(a *FieldAccessPredicate,hash func(Exp)(uint32,bool))(uint32,bool){
    if !scopedSourceGoCallFixedOwned(a)||hash==nil{return 0,false}
    loc,known:=hash(a.loc)
    if !known{return 0,false}
    permission,known:=sourceAccessPermissionProductHash(a,hash)
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("FieldAccessPredicate",loc,permission)
}

// On an unchanged rule occurrence demand the actual lazy first-list
// children. The second slot is an Option, not a flattened node or Perm().
// Verify the retained slot/carrier against its concrete constructor.
func ScopedSourceFieldAccessPredicateReadChildren(a *FieldAccessPredicate)(*FieldAccess,rt.Option[Exp],bool){
    no:=rt.None[Exp]()
    if !scopedSourceGoCallFixedOwned(a){return nil,no,false}
    children:=a.Children()
    if len(children)!=2{return nil,no,false}
    loc,ok:=children[0].(*FieldAccess)
    if !ok||!scopedSourceGoCallFixedOwned(loc)||loc!=a.loc{return nil,no,false}
    perm,ok:=children[1].(rt.Option[Exp])
    if !ok{return nil,no,false}
    v,defined:=perm.Unpack()
    original,originalDefined:=a.PermExp().Unpack()
    if defined!=originalDefined{return nil,no,false}
    if defined&&(!scopedSourceGoCallFixedOwned(v)||v!=original){return nil,no,false}
    return loc,perm,true
}

// Called after actual mapped first-list List equality reports different.
// Strategy traverses Some(value) and reconstructs Some; None stays None.
// Constructor-mirror projection uses that mapped Option unflattened and
// original Node metadata. No arbitrary product/reflection fallback.
func ScopedSourceRebuildFieldAccessPredicate(a *FieldAccessPredicate,loc *FieldAccess,perm rt.Option[Exp])(*FieldAccessPredicate,bool){
    if ScopedSourceAccessPermissionMarked(a){return nil,false}
    if !scopedSourceGoCallFixedOwned(a)||!scopedSourceGoCallFixedOwned(loc){return nil,false}
    if v,defined:=perm.Unpack();defined&&!scopedSourceGoCallFixedOwned(v){return nil,false}
    constructor:=RewritableObj.primaryConstructors(a)
    first:=[]any{loc,perm}
    second:=a.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position)
    info,iok:=second[1].(Info)
    trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,m:=range []any{pos,info,trafo}{
        pointer:=reflect.ValueOf(m)
        if pointer.Kind()==reflect.Pointer&&pointer.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,second...)).(*FieldAccessPredicate)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    return result,true
}
