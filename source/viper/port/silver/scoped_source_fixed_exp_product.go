// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Silver Expression.scala823,891,1121,1137; actual fixed first-list
// Exp product fields shared by independent GoCall and Trigger domains.
package silver

import "gobra-direct/viper/deps/scalavalue"

// Exact actual classes and ordered getters. Selection and method-value
// binding do not demand a child, its derived Typ, or lazy Children.
func sourceFixedLookupGetters(e Exp)(string,[]func() Exp,bool){
    if !scopedSourceGoCallFixedOwned(e){return "",nil,false}
    switch x:=e.(type){
    case *SeqIndex:return "SeqIndex",[]func() Exp{x.S,x.Idx},true
    case *SeqLength:return "SeqLength",[]func() Exp{x.S},true
    case *MapLookup:return "MapLookup",[]func() Exp{x.Base,x.Key},true
    // Actual constructor order is key then base, unlike MapLookup.
    case *MapContains:return "MapContains",[]func() Exp{x.Key,x.Base},true
    default:return "",nil,false
    }
}

type scopedSourceFixedExpGetters func(Exp)(string,[]func() Exp,bool)

// One owner-neutral source generated product law: invoke each getter
// only immediately before its source child hash, then combine class
// prefix and first-list hashes. No inferred host or structural fallback.
func sourceFixedExpProductHash(e Exp,fields scopedSourceFixedExpGetters,hash func(Exp)(uint32,bool))(uint32,bool){
    tag,getters,known:=fields(e)
    if !known||hash==nil{return 0,false}
    hashes:=make([]uint32,len(getters))
    for i,get:=range getters{
        hashes[i],known=hash(get())
        if !known{return 0,false}
    }
    return scalavalue.ScalaCaseClassValueHash(tag,hashes...)
}

// Same retained occurrence, exact class, then source ordered equality.
// The caller independently establishes its selected recursive domain.
func sourceFixedExpProductEqual(a,b Exp,fields scopedSourceFixedExpGetters,equal func(Exp,Exp)(bool,bool))(bool,bool){
    at,ag,ak:=fields(a)
    bt,bg,bk:=fields(b)
    if !ak||!bk||equal==nil{return false,false}
    if a==b{return true,true}
    if at!=bt{return false,true}
    if len(ag)!=len(bg){return false,false}
    for i,get:=range ag{
        same,known:=equal(get(),bg[i]())
        if !known||!same{return same,known}
    }
    return true,true
}
