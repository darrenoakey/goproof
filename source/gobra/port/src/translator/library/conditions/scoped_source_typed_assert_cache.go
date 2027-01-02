// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned FunctionGenerator.scala38–49: typedAssertFunc.genMap is immutable
// Scala Map[Type, Function], distinct from the generated Member List.
package conditions

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util/scalasilver"
    "gobra-direct/viper/rt"
    ast "gobra-direct/viper/silver"
)

// One actual cache per owner; no native fallback or dual write in source mode.
type typedAssertCache interface {
    get(ast.Type)(*ast.Function,bool)
    put(ast.Type,*ast.Function)
}

type legacyTypedAssertCache struct { values rt.Map[ast.Type,*ast.Function] }
func(c *legacyTypedAssertCache)get(t ast.Type)(*ast.Function,bool){return c.values.Get(t).Unpack()}
func(c *legacyTypedAssertCache)put(t ast.Type,f *ast.Function){c.values=c.values.Updated(t,f)}

type sourceTypedAssertCache struct{ values scalachamp.Map[ast.Type,*ast.Function] }
func newSourceTypedAssertCache()*sourceTypedAssertCache{
    keys,known:=scalachamp.NewOps(scalasilver.SourceTypeHash,scalasilver.SourceTypeEqual,scalasilver.SourceTypeSame)
    if !known{panic("source typed assertion key operations unavailable")}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b *ast.Function)(bool,bool){
        if a==nil||b==nil{return false,false};return a==b,true
    })
    if !known{panic("source typed assertion Map operations unavailable")}
    values,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known{panic("source typed assertion Map initialization unavailable")}
    return &sourceTypedAssertCache{values:values}
}
func(c *sourceTypedAssertCache)get(t ast.Type)(*ast.Function,bool){
    value,found,known:=c.values.Get(t)
    if !known{panic("source typed assertion Map lookup unavailable")}
    return value,found
}
func(c *sourceTypedAssertCache)put(t ast.Type,f *ast.Function){
    next,known:=c.values.Updated(t,f)
    if !known{panic("source typed assertion Map update unavailable")}
    c.values=next
}
