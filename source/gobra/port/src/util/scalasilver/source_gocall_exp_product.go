// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Expression.scala and Program.scala first-list products.
// Scala 2.13.18 generated product hash/equality for an explicitly closed
// Silver Exp key family. Product getter admission is not a lazy Children
// demand. No arbitrary sequence, map, extension or metadata key fallback.
package scalasilver

import (
    "unicode/utf8"
    vpr "gobra-direct/viper/silver"
)

// Existing selected scalar/operator products and the newly admitted
// fixed collection-expression classes share one recursive domain. The
// fixed-class owner check and deferred getter construction make no child
// demands; neither a native Go type name nor a Trigger root-domain check
// establishes a broader GoCall product.
func sourceGoCallNodeAdmitted(n vpr.Node)bool{
    if x,ok:=n.(*vpr.Result);ok{return sourceGoCallOwnedOccurrence(x)}
    switch x:=n.(type){
    case *vpr.Forall,*vpr.Exists:
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(n.(vpr.QuantifiedExp));return marked&&known
    case *vpr.Trigger:
        marked,known:=vpr.ScopedSourceTriggerProductStatus(x);return marked&&known
    case *vpr.PredicateAccessPredicate:
        if !vpr.ScopedSourceAccessPermissionMarked(x){return false}
        _,known:=vpr.ScopedSourceAccessPermissionOption(x);return known&&sourceOutlineNodeAdmitted(x)
    case *vpr.PredicateAccess:
        return vpr.ScopedSourcePredicateAccessLowerAdmitted(x)&&sourceOutlineNodeAdmitted(x)
    }
    if sourceOutlineNodeAdmitted(n){return true}
    if x,ok:=n.(*vpr.FuncApp);ok{return sourceGoCallOwnedOccurrence(x)}
    e,ok:=n.(vpr.Exp);if !ok{return false}
    _,_,known:=vpr.ScopedSourceGoCallFixedCollectionGetters(e)
    return known
}

func sourceGoCallFixedGetters(n vpr.Node)(string,[]func()vpr.Exp,bool){
    e,ok:=n.(vpr.Exp);if !ok{return "",nil,false}
    return vpr.ScopedSourceGoCallFixedCollectionGetters(e)
}
func sourceGoCallProductTag(n vpr.Node)(string,bool){
    if tag,_,known:=sourceGoCallFixedGetters(n);known{return tag,true}
    return sourceCauseNodeTag(n)
}

func sourceGoCallProductGetters(n vpr.Node)([]func()vpr.Node,bool){return vpr.ScopedSourceSelectedExpGetters(n)}

// Pure domain admission. The active path detects cycles without forbidding
// shared DAG occurrences; no source hash call, no lazy Children, no scope
// search. The Name/Type fields are the original constructor first-list.
func sourceGoCallProductAdmitted(n vpr.Node,active map[vpr.Node]bool)bool{
    if !sourceGoCallNodeAdmitted(n)||active[n]{return false}
    active[n]=true
    defer delete(active,n)
    switch x:=n.(type){
    case *vpr.LocalVar:return SourceLocalVarAdmitted(x)
    case *vpr.Result:return vpr.SourceLocalVarTypeAdmitted(x.Typ())
    case *vpr.LocalVarDecl:return utf8.ValidString(x.Name())&&vpr.SourceLocalVarTypeAdmitted(x.Typ())
    case *vpr.Field:return utf8.ValidString(x.Name())&&vpr.SourceLocalVarTypeAdmitted(x.Typ())
    case *vpr.IntLit:return x.I()!=nil
    case *vpr.FuncApp:
        if !utf8.ValidString(x.Funcname()){return false}
        args,known:=vpr.ScopedSourceFuncAppArgs(x)
        return known&&args.Each(func(child vpr.Exp)bool{return sourceGoCallProductAdmitted(child,active)})
    case *vpr.DomainFuncApp:
        if !utf8.ValidString(x.Funcname()){return false}
        args,_,known:=vpr.ScopedSourceDomainAppFields(x)
        return known&&args.Each(func(child vpr.Exp)bool{return sourceGoCallProductAdmitted(child,active)})
    case *vpr.Forall,*vpr.Exists:
        return vpr.ScopedSourceQuantifiedProductEach(n.(vpr.QuantifiedExp),func(child vpr.Node)bool{return sourceGoCallProductAdmitted(child,active)})
    case *vpr.Trigger:
        return vpr.ScopedSourceTriggerProductEach(x,func(child vpr.Exp)bool{return sourceGoCallProductAdmitted(child,active)})
    case *vpr.PredicateAccess:
        args,known:=vpr.ScopedSourcePredicateAccessArgs(x)
        return known&&args.Each(func(child vpr.Exp)bool{return sourceGoCallProductAdmitted(child,active)})&&utf8.ValidString(x.PredicateName())
    case *vpr.PredicateAccessPredicate:
        if !sourceGoCallProductAdmitted(x.Loc(),active){return false}
        permission,known:=vpr.ScopedSourceAccessPermissionOption(x)
        return known&&(permission.IsEmpty()||sourceGoCallProductAdmitted(permission.Get(),active))
    case *vpr.FieldAccessPredicate:
        // First-list loc then true Option carrier; not derived Perm().
        if !sourceGoCallProductAdmitted(x.Loc(),active){return false}
        if vpr.ScopedSourceAccessPermissionMarked(x){
            permission,known:=vpr.ScopedSourceAccessPermissionOption(x);if !known{return false}
            return permission.IsEmpty()||sourceGoCallProductAdmitted(permission.Get(),active)
        }
        permission,defined:=x.PermExp().Unpack()
        return !defined||sourceGoCallProductAdmitted(permission,active)
    }
    getters,known:=sourceGoCallProductGetters(n)
    if !known{return false}
    for _,get:=range getters{if !sourceGoCallProductAdmitted(get(),active){return false}}
    return true
}

func SourceGoCallExpAdmitted(x vpr.Exp)bool{
    return sourceGoCallProductAdmitted(x,make(map[vpr.Node]bool))
}

func sourceGoCallProductHash(n vpr.Node)(uint32,bool){return vpr.ScopedSourceSelectedProductHash(n,sourceCauseNodeTag)}

func SourceGoCallExpHash(x vpr.Exp)(uint32,bool){
    if !SourceGoCallExpAdmitted(x){return 0,false}
    return sourceGoCallProductHash(x)
}
type sourceGoCallProductPair struct{a,b vpr.Node}

// Actual case-class equality across mixed admitted expression trees.
// Reuse the existing scalar, BigInt and Name/Type leaf law; for compound
// products the same ordered deferred getter projection recurses with
// this broader child law. No pointer inequality as structural inequality.
func sourceGoCallProductEqual(a,b vpr.Node,active map[sourceGoCallProductPair]bool)(bool,bool){
    if !sourceGoCallNodeAdmitted(a)||!sourceGoCallNodeAdmitted(b){return false,false}
    if a==b{return true,true}
    at,ak:=sourceGoCallProductTag(a);bt,bk:=sourceGoCallProductTag(b)
    if !ak||!bk{return false,false}
    if at!=bt{return false,true}
    pair:=sourceGoCallProductPair{a,b}
    if active[pair]{return false,false}
    active[pair]=true
    defer delete(active,pair)
    if _,_,fixed:=sourceGoCallFixedGetters(a);fixed{
        x,xok:=a.(vpr.Exp);y,yok:=b.(vpr.Exp)
        if !xok||!yok{return false,false}
        return SourceGoCallFixedCollectionEqual(x,y,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,active)
        })
    }
    if x,ok:=a.(*vpr.FuncApp);ok{
        y,ok:=b.(*vpr.FuncApp);if !ok{return false,false}
        return vpr.ScopedSourceFuncAppEqual(x,y,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,active)
        })
    }
    if x,ok:=a.(*vpr.DomainFuncApp);ok{
        y,ok:=b.(*vpr.DomainFuncApp);if !ok{return false,false}
        return vpr.ScopedSourceDomainAppEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,active)})
    }
    switch x:=a.(type){
    case *vpr.Forall,*vpr.Exists:
        y,ok:=b.(vpr.QuantifiedExp);if !ok{return false,false}
        return vpr.ScopedSourceQuantifiedProductEqual(a.(vpr.QuantifiedExp),y,func(l,r vpr.Node)(bool,bool){return sourceGoCallProductEqual(l,r,active)})
    case *vpr.Trigger:
        y,ok:=b.(*vpr.Trigger);if !ok{return false,false}
        return vpr.ScopedSourceTriggerProductEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,active)})
    case *vpr.PredicateAccess:
        y,ok:=b.(*vpr.PredicateAccess);if !ok{return false,false}
        return vpr.ScopedSourcePredicateAccessEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,active)})
    case *vpr.PredicateAccessPredicate:
        y,ok:=b.(*vpr.PredicateAccessPredicate);if !ok{return false,false}
        return vpr.ScopedSourceLowerAccessPredicateEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,active)})
    }
    if x,ok:=a.(*vpr.FieldAccessPredicate);ok{
        y,ok:=b.(*vpr.FieldAccessPredicate);if !ok{return false,false}
        return vpr.ScopedSourceFieldAccessPredicateEqual(x,y,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,active)
        })
    }
    ag,ak:=sourceGoCallProductGetters(a);bg,bk:=sourceGoCallProductGetters(b)
    if !ak||!bk||len(ag)!=len(bg){return false,false}
    if len(ag)==0{return SourceCauseNodeEqual(a,b)}
    for i,get:=range ag{
        same,known:=sourceGoCallProductEqual(get(),bg[i](),active)
        if !known||!same{return same,known}
    }
    return true,true
}

func SourceGoCallExpEqual(a,b vpr.Exp)(bool,bool){
    if !SourceGoCallExpAdmitted(a)||!SourceGoCallExpAdmitted(b){return false,false}
    return sourceGoCallProductEqual(a,b,make(map[sourceGoCallProductPair]bool))
}
func SourceGoCallExpSame(a,b vpr.Exp)(bool,bool){
    if !SourceGoCallExpAdmitted(a)||!SourceGoCallExpAdmitted(b){return false,false}
    return a==b,true
}
