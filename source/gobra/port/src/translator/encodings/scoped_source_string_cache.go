// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned StringEncoding.scala33,183–193,264–309 actual encodedStrings owner.
package encodings

import (
    "gobra-direct/viper/deps/scalachamp"
    gobrautil "gobra-direct/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

type stringLiteralCache interface{
    get(gobrautil.GoString)(*vpr.DomainFunc,bool)
    put(gobrautil.GoString,*vpr.DomainFunc)
    entries()[]rt.Tuple2[gobrautil.GoString,*vpr.DomainFunc]
}
type legacyStringLiteralCache struct{values rt.Map[gobrautil.GoString,*vpr.DomainFunc]}
func(c *legacyStringLiteralCache)get(k gobrautil.GoString)(*vpr.DomainFunc,bool){return c.values.Lookup(k)}
func(c *legacyStringLiteralCache)put(k gobrautil.GoString,v *vpr.DomainFunc){c.values=c.values.Updated(k,v)}
func(c *legacyStringLiteralCache)entries()[]rt.Tuple2[gobrautil.GoString,*vpr.DomainFunc]{return c.values.Entries()}

type sourceStringLiteralCache struct{values scalachamp.Map[gobrautil.GoString,*vpr.DomainFunc]}
func newSourceStringLiteralCache()*sourceStringLiteralCache{
    keys,known:=scalachamp.NewOps(gobrautil.SourceGoStringHash,gobrautil.SourceGoStringEqual,gobrautil.SourceGoStringSame)
    if !known{panic("source encoded string key operations unavailable")}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b *vpr.DomainFunc)(bool,bool){
        if a==nil||b==nil{return false,false};return a==b,true
    })
    if !known{panic("source encoded string Map operations unavailable")}
    values,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known{panic("source encoded string Map initialization unavailable")}
    return &sourceStringLiteralCache{values:values}
}
func(c *sourceStringLiteralCache)get(k gobrautil.GoString)(*vpr.DomainFunc,bool){
    value,found,known:=c.values.Get(k)
    if !known{panic("source encoded string Map lookup unavailable")}
    return value,found
}
func(c *sourceStringLiteralCache)put(k gobrautil.GoString,v *vpr.DomainFunc){
    next,known:=c.values.Updated(k,v)
    if !known{panic("source encoded string Map update unavailable")}
    c.values=next
}
func(c *sourceStringLiteralCache)entries()[]rt.Tuple2[gobrautil.GoString,*vpr.DomainFunc]{
    out:=make([]rt.Tuple2[gobrautil.GoString,*vpr.DomainFunc],0,c.values.Len())
    if !c.values.Each(func(entry scalachamp.MapEntry[gobrautil.GoString,*vpr.DomainFunc])bool{
        out=append(out,rt.T2(entry.Key,entry.Value));return true
    }){panic("source encoded string Map iteration unavailable")}
    return out
}
