// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Expression.scala464,536,542,745,823,891,1121,1137;
// Program.scala354. Existing selected LocalVar and source Type key law.
// Actual first-list selected expression values, not derived types,
// trigger validity, solver equality, or arbitrary expression products.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
)

// Closed selected concrete source products used as potential trigger
// terms or their children. No FieldAccess-as-PossibleTrigger claim;
// source FieldAccess is admitted only as a value product.
func sourceTriggerExpressionKeyClass(exp Exp)(string,bool){
    var tag string
    switch x:=exp.(type){
    case *FuncApp:
        args,known:=ScopedSourceFuncAppArgs(x)
        if !known||!args.lowerMarked{return "",false}
        tag="FuncApp"
    case *DomainFuncApp:
        if _,_,known:=ScopedSourceDomainAppFields(x);!known{return "",false}
        tag="DomainFuncApp"
    case *LocalVar:tag="LocalVar"
    case *FieldAccess:tag="FieldAccess"
    case *SeqIndex,*SeqLength,*MapLookup,*MapContains:
        tag,_,known:=sourceFixedLookupGetters(exp)
        return tag,known
    case *Old:tag="Old"
    case *LabelledOld:tag="LabelledOld"
    default:return "",false
    }
    v:=reflect.ValueOf(exp)
    if v.Kind()!=reflect.Pointer||v.IsNil(){return "",false}
    owner,ok:=exp.(interface{Self()any})
    return tag,ok&&owner.Self()==exp
}

func sourceTriggerFieldKeyEqual(x,y *Field)(bool,bool){
    if x==nil||y==nil||x.Self()!=x||y.Self()!=y{return false,false}
    return SourceFieldProductEqual(x,y,func(a,b Type)(bool,bool){
        return SourceCauseTypeEqual(a,b,make(map[SourceCauseTypePair]bool))
    })
}
func sourceTriggerFieldKeyHash(x *Field)(uint32,bool){
    if x==nil||x.Self()!=x{return 0,false}
    return SourceFieldProductHash(x,func(typ Type)(uint32,bool){
        if !sourceLocalVarTypeAdmitted(typ,make(map[Type]bool)){return 0,false}
        return SourceTypeHash(typ)
    })
}

type sourceTriggerExpressionKeyPair struct{ left,right Exp }
func ScopedSourceTriggerExpressionEqual(left,right Exp)(bool,bool){
    return sourceTriggerExpressionEqual(left,right,make(map[sourceTriggerExpressionKeyPair]bool))
}
func sourceTriggerExpressionEqual(left,right Exp,active map[sourceTriggerExpressionKeyPair]bool)(bool,bool){
    l,lk:=sourceTriggerExpressionKeyClass(left)
    r,rk:=sourceTriggerExpressionKeyClass(right)
    if !lk||!rk{return false,false}
    if l!=r{return false,true}
    if left==right{return true,true}
    key:=sourceTriggerExpressionKeyPair{left,right}
    if active[key]{return false,false}
    active[key]=true
    defer delete(active,key)
    compare:=func(a,b Exp)(bool,bool){return sourceTriggerExpressionEqual(a,b,active)}
    switch x:=left.(type){
    case *FuncApp:return ScopedSourceFuncAppEqual(x,right.(*FuncApp),compare)
    case *DomainFuncApp:return ScopedSourceDomainAppEqual(x,right.(*DomainFuncApp),compare)
    case *LocalVar:
        return SourceLocalVarEqual(x,right.(*LocalVar))
    case *FieldAccess:
        y:=right.(*FieldAccess)
        same,known:=compare(x.Rcv(),y.Rcv())
        if !known||!same{return same,known}
        return sourceTriggerFieldKeyEqual(x.Field(),y.Field())
    case *SeqIndex,*SeqLength,*MapLookup,*MapContains:
        return sourceFixedExpProductEqual(left,right,sourceFixedLookupGetters,compare)
    case *Old:return compare(x.Exp(),right.(*Old).Exp())
    case *LabelledOld:
        y:=right.(*LabelledOld)
        same,known:=compare(x.Exp(),y.Exp())
        if !known||!same{return same,known}
        return SourceCauseStringEqual(x.OldLabel(),y.OldLabel())
    }
    return false,false
}

func ScopedSourceTriggerExpressionHash(exp Exp)(uint32,bool){
    return sourceTriggerExpressionHash(exp,make(map[Exp]bool))
}
func sourceTriggerExpressionHash(exp Exp,active map[Exp]bool)(uint32,bool){
    tag,known:=sourceTriggerExpressionKeyClass(exp)
    if !known||active[exp]{return 0,false}
    active[exp]=true
    defer delete(active,exp)
    hash:=func(e Exp)(uint32,bool){return sourceTriggerExpressionHash(e,active)}
    one:=func(e Exp)(uint32,bool){
        h,known:=hash(e)
        if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash(tag,h)
    }
    switch x:=exp.(type){
    case *FuncApp:return ScopedSourceFuncAppHash(x,hash)
    case *DomainFuncApp:return ScopedSourceDomainAppHash(x,hash)
    case *LocalVar:return SourceLocalVarHash(x)
    case *FieldAccess:
        h,known:=hash(x.Rcv())
        if !known{return 0,false}
        j,known:=sourceTriggerFieldKeyHash(x.Field())
        if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash(tag,h,j)
    case *SeqIndex,*SeqLength,*MapLookup,*MapContains:
        return sourceFixedExpProductHash(exp,sourceFixedLookupGetters,hash)
    case *Old:return one(x.Exp())
    case *LabelledOld:
        h,known:=hash(x.Exp())
        if !known{return 0,false}
        j,known:=scalavalue.ScalaUTF16StringHash(x.OldLabel())
        if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash(tag,h,j)
    }
    return 0,false
}
