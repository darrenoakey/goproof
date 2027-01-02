// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala306–321 actual AccessPredicate first-list Option.
// Scala 2.13.18 source Some/None product identity and value law.
package silver

import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/scalavalue"
)
func sourceAccessOptionEqual(a,b sourceoption.Option[Exp],equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !a.Known()||!b.Known()||equal==nil{return false,false}
    if sourceoption.Same(a,b){return true,true}
    if a.IsEmpty()!=b.IsEmpty(){return false,true}
    if a.IsEmpty(){return true,true}
    return equal(a.Get(),b.Get())
}
func sourceAccessOptionHash(a sourceoption.Option[Exp],hash func(Exp)(uint32,bool))(uint32,bool){
    if !a.Known()||hash==nil{return 0,false}
    if a.IsEmpty(){return scalavalue.ScalaCaseClassValueHash("None")}
    h,known:=hash(a.Get())
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Some",h)
}
func sourceAccessOptionPairAdmitted(a,b AccessPredicate)bool{
    am,bm:=ScopedSourceAccessPermissionMarked(a),ScopedSourceAccessPermissionMarked(b)
    if am!=bm{return false}
    if !am{return true}
    _,ak:=ScopedSourceAccessPermissionOption(a)
    _,bk:=ScopedSourceAccessPermissionOption(b)
    return ak&&bk
}
func sourceAccessPermissionProductEqual(a,b AccessPredicate,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !sourceAccessOptionPairAdmitted(a,b){return false,false}
    if ScopedSourceAccessPermissionMarked(a){
        av,ak:=ScopedSourceAccessPermissionOption(a)
        bv,bk:=ScopedSourceAccessPermissionOption(b)
        if !ak||!bk{return false,false}
        return sourceAccessOptionEqual(av,bv,equal)
    }
    switch x:=a.(type){
    case *FieldAccessPredicate:
        y,ok:=b.(*FieldAccessPredicate);if !ok{return false,true}
        return ScopedSourceExpOptionEqual(x.PermExp(),y.PermExp(),equal)
    case *PredicateAccessPredicate:
        y,ok:=b.(*PredicateAccessPredicate);if !ok{return false,true}
        return ScopedSourceExpOptionEqual(x.PermExp(),y.PermExp(),equal)
    }
    return false,false
}
func sourceAccessPermissionProductHash(a AccessPredicate,hash func(Exp)(uint32,bool))(uint32,bool){
    if ScopedSourceAccessPermissionMarked(a){
        option,known:=ScopedSourceAccessPermissionOption(a)
        if !known{return 0,false}
        return sourceAccessOptionHash(option,hash)
    }
    switch x:=a.(type){
    case *FieldAccessPredicate:return ScopedSourceExpOptionHash(x.PermExp(),hash)
    case *PredicateAccessPredicate:return ScopedSourceExpOptionHash(x.PermExp(),hash)
    }
    return 0,false
}

// Actual lower permission first-list product, loc before retained Option.
// Only marked class-specific constructor sites; never native fallback.
func ScopedSourceLowerAccessPredicateEqual(a,b AccessPredicate,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !ScopedSourceAccessPermissionMarked(a)||!ScopedSourceAccessPermissionMarked(b)||!sourceAccessOptionPairAdmitted(a,b)||equal==nil{return false,false}
    switch a.(type){
    case *FieldAccessPredicate:if _,ok:=b.(*FieldAccessPredicate);!ok{return false,true}
    case *PredicateAccessPredicate:if _,ok:=b.(*PredicateAccessPredicate);!ok{return false,true}
    default:return false,false
    }
    if a==b{return true,true}
    same,known:=equal(a.Loc(),b.Loc())
    if !known||!same{return same,known}
    return sourceAccessPermissionProductEqual(a,b,equal)
}
