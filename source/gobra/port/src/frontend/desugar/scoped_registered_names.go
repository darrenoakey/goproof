// Pinned Gobra Desugar.scala:3402–3449,3473–3500,3980–4001.
// Dormant actual source registeredInterfaces/Domains/Adts immutable Sets.
package desugar

import (
    "gobra-direct/frontend/info"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    "unicode/utf8"
)

type scopedRegisteredNames struct{
    interfaces,domains,adts scalachamp.Set[string]
}
func newScopedRegisteredNames()*scopedRegisteredNames{
    // Valid native strings preserve JVM value equality/UTF16 hash, not
    // original String references. Omit only the reference-eq shortcut:
    // in HashSet.incl a same String reference must have the same pure
    // hash and value equality, returning the exact old node anyway.
    // No fabricated reference identity or builder duplicate replacement.
    ops,ok:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return a==b,true
        },
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return false,true
        })
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source registered name Set ops"})}
    i,ok:=scalachamp.Empty(ops,scalachamp.SetFactory);if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source interfaces Set.empty"})}
    d,ok:=scalachamp.Empty(ops,scalachamp.SetFactory);if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source domains Set.empty"})}
    a,ok:=scalachamp.Empty(ops,scalachamp.SetFactory);if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source adts Set.empty"})}
    return &scopedRegisteredNames{i,d,a}
}
func (d *desugarer) requireScopedRegisteredNames()*scopedRegisteredNames{
    if d==nil||d.scopedAttribution==nil||d.scopedRegisteredNames==nil{
        panic(scopedLoweringAttributionUnavailable{stage:"source registered names"})
    }
    return d.scopedRegisteredNames
}

// Source !registered.contains(name) && info == t.context.getTypeInfo.
// Evaluate the actual source context getter only after the contains guard;
// mark before the corresponding source body or finalizing closure.
func (d *desugarer) scopedRegisterName(set *scalachamp.Set[string],name string,owner func()info.TypeInfo)bool{
    if !utf8.ValidString(name){panic(scopedLoweringAttributionUnavailable{stage:"source registered name string"})}
    exists,ok:=set.Contains(name)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source registered names contains"})}
    if exists{return false}
    if d.info!=owner(){return false}
    next,ok:=set.Add(name)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source registered names incl"})}
    *set=next
    return true
}
