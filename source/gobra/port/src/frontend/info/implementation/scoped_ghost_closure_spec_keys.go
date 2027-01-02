// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// GhostAssignability.scala55–75: actual closure spec target captured
// args Val, retained paramKeys Vector.toSet through shared exact Scala
// immutable compact Set / CHAMP builder, no native string map.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "unicode/utf8"
)

func sourceClosureSpecTargetArgs(target st.ClosureSpecTarget)ast.SourceParameterVector{
    switch t:=target.(type){
    case *st.ClosureSpec:return t.ScopedSourceArgsVector()
    case *st.Closure:return t.ScopedSourceArgsVector()
    }
    panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec target args Vector"})
}

func sourceClosureSpecKeysSet(keys ast.SourceBackendAnnotationValuesVector)scalachamp.Set[string]{
    // Existing admitted JVM value String law. Reference shortcut
    // is not invented: pure equal Strings have the same value/hash;
    // no source representative identity is exposed by contains.
    ops,ok:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return a==b,true
        },
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return false,true
        })
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key Set ops"})}
    if keys.Len()==0{
        set,known:=scalachamp.Empty(ops,scalachamp.SetFactory)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key Set.empty"})}
        return set
    }
    builder,ok:=scalachamp.NewBuilder(ops,scalachamp.SetFactory)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key Set builder"})}
    for i:=0;i<keys.Len();i++{
        key,known:=keys.SourceBackendAnnotationValueAt(i)
        if !known || !utf8.ValidString(key)||!builder.Add(key){panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key Set add"})}
    }
    return builder.Result()
}
func sourceClosureSpecKeyContains(set scalachamp.Set[string],name string)bool{
    if !utf8.ValidString(name){panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key String"})}
    found,known:=set.Contains(name)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual closure spec key Set contains"})}
    return found
}
