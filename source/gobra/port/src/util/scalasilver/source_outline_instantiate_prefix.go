// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual bounded source Expressions.scala240–245 instantiateVariables,
// Sanitizer.scala85–87,152–155 initial Context. No replacement strategy,
// actual binder renaming, or successful expression rewrite here.
package scalasilver

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

// String text is a value projection, not an occurrence-identity witness.
func sourceOutlineStringSame(a,b string)(bool,bool){
    same,known:=sourceCauseStringEqual(a,b)
    if !known{return false,false}
    if !same{return false,true}
    return false,false
}

type SourceOutlineInstantiationContext struct{
    names *scalachamp.Ops[string]
    scope scalachamp.Set[string]
    replacements scalachamp.Map[string,*vpr.LocalVar]
    renaming scalachamp.Map[string,string]
}

// Actual variables.map(_.name).zip(values).toMap. The selected source
// Outline arguments/formals are concrete LocalVar occurrences. No
// inferred String ref equality on equal text. Map duplicate operations
// use the reviewed source factory/representative callbacks.
func(d *SourceOutlineLocalVarCollections)InstantiationPrefix(expression vpr.Exp,variables,values []*vpr.LocalVar)(SourceOutlineInstantiationContext,bool){
    if d==nil||d.ops==nil||len(variables)!=len(values){return SourceOutlineInstantiationContext{},false}
    // Source assert of equal lengths precedes actual map. Mismatched
    // lengths are outside this actual generated prefix domain.
    names:=make([]string,len(variables))
    for i,v:=range variables{
        if !sourceOutlineNodeAdmitted(v){return SourceOutlineInstantiationContext{},false}
        names[i]=v.Name()
    }
    zipped:=make([]scalachamp.MapEntry[string,*vpr.LocalVar],len(names))
    for i,name:=range names{zipped[i]=scalachamp.MapEntry[string,*vpr.LocalVar]{Key:name,Value:values[i]}}
    keys,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,sourceCauseStringEqual,sourceOutlineStringSame)
    if !known{return SourceOutlineInstantiationContext{},false}
    ops,known:=scalachamp.NewMapOps(keys,SourceLocalVarSame)
    if !known{return SourceOutlineInstantiationContext{},false}
    builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known{return SourceOutlineInstantiationContext{},false}
    for _,kv:=range zipped{
        // Pure bounded admission before compact Map1-4 could retain
        // malformed values or String data without hashing.
        if !utf8.ValidString(kv.Key){return SourceOutlineInstantiationContext{},false}
        if !sourceOutlineNodeAdmitted(kv.Value)||!SourceLocalVarAdmitted(kv.Value){return SourceOutlineInstantiationContext{},false}
        if !builder.Add(kv.Key,kv.Value){return SourceOutlineInstantiationContext{},false}
    }
    replacements:=builder.Result()

    // Source (expression +: replacements.values.toSeq): complete Map
    // values iteration first and preserve its retained representative order.
    replacementsSeq:=make([]vpr.Exp,0,replacements.Len())
    if !replacements.Each(func(kv scalachamp.MapEntry[string,*vpr.LocalVar])bool{
        replacementsSeq=append(replacementsSeq,kv.Value);return true
    }){return SourceOutlineInstantiationContext{},false}
    exprs:=append([]vpr.Exp{expression},replacementsSeq...)
    var freeNames []string
    for _,e:=range exprs{
        ignore,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory)
        if !known{return SourceOutlineInstantiationContext{},false}
        free,known:=d.sourceFreeVars(e,ignore,make(map[vpr.Node]bool))
        if !known{return SourceOutlineInstantiationContext{},false}
        // Actual freeVariables(e).map(_.name) creates its source Set
        // factory even though all admitted elements are LocalVar.
        mapped,known:=scalachamp.NewBuilder(keys,free.Factory())
        if !known{return SourceOutlineInstantiationContext{},false}
        if !free.Each(func(v *vpr.LocalVar)bool{return mapped.Add(v.Name())}){return SourceOutlineInstantiationContext{},false}
        if !mapped.Result().Each(func(name string)bool{freeNames=append(freeNames,name);return true}){
            return SourceOutlineInstantiationContext{},false
        }
    }
    // InstantiateVariables calls Sanitizer with the real empty scope.
    // EmptySet.concat of the projected free-name sequence takes the
    // generic Set factory, not Set-to-Set shortcut or native map.
    scopeBuilder,known:=scalachamp.NewBuilder(keys,scalachamp.SetFactory)
    if !known||!scopeBuilder.AddValues(freeNames){return SourceOutlineInstantiationContext{},false}
    renamingOps,known:=scalachamp.NewMapOps(keys,sourceOutlineStringSame)
    if !known{return SourceOutlineInstantiationContext{},false}
    renaming,known:=scalachamp.EmptyMap(renamingOps,scalachamp.SmallMapFactory)
    if !known{return SourceOutlineInstantiationContext{},false}
    return SourceOutlineInstantiationContext{keys,scopeBuilder.Result(),replacements,renaming},true
}
