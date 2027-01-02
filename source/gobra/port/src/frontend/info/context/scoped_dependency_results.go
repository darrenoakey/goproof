// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Info.scala:152–172,340–351; PackageResolver.scala:35–42;
// Scala 2.13.18 IterableOnce.scala toMap, immutable Map.scala Map.from
// and MapBuilderImpl, StrictOptimizedIterableOps.partitionMap,
// HashMap.scala BitmapIndexedMapNode.foreach and HashCollisionMapNode.
// Dormant actual source task dependency map and successful partition.
package context

import (
    "unicode/utf8"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

type scopedJoinedDependencyOccurrence struct {
    key frontend.AbstractImport
    result TypeCheckResult
}
type scopedSuccessfulDependency struct {
    key frontend.AbstractImport
    owner info.ExternalTypeInfo
}
type scopedDependencyMapEntry = scalachamp.MapEntry[frontend.AbstractImport,TypeCheckResult]

type scopedDependencyResults struct {
    occurrenceKeys []frontend.AbstractImport
    values scalachamp.Map[frontend.AbstractImport,TypeCheckResult]
}

func scopedAdmittedDependencyKey(k frontend.AbstractImport) bool {
    switch k:=k.(type) {
    case frontend.BuiltInImport:return true
    case frontend.RegularImport:return utf8.ValidString(k.ImportPath)
    default:return false
    }
}

func scopedDependencyKeyEqual(a,b frontend.AbstractImport) (bool,bool) {
    if !scopedAdmittedDependencyKey(a)||!scopedAdmittedDependencyKey(b){return false,false}
    // The exact sealed case object and case class have only the source
    // String value field. Equality of valid UTF8 spellings is equivalent
    // to their decoded UTF16 String equality; no normalization.
    switch a:=a.(type) {
    case frontend.BuiltInImport:
        _,ok:=b.(frontend.BuiltInImport);return ok,true
    case frontend.RegularImport:
        other,ok:=b.(frontend.RegularImport)
        return ok&&a.ImportPath==other.ImportPath,true
    default:return false,false
    }
}

func newScopedDependencyMapBuilder[V any]() *scalachamp.MapBuilder[frontend.AbstractImport,V] {
    keys,ok:=scalachamp.NewOps(scopedSourceCacheImportHash,scopedDependencyKeyEqual,
        func(a,b frontend.AbstractImport)(bool,bool){
            // The actual source MapBuilder never asks key identity.
            // RegularImport is a fresh Scala case class, not a Go
            // value occurrence witness. Do not invent its identity.
            return false,false
        })
    if !ok{util.Violation("scoped source dependency Map key operations are unavailable")}
    ops,ok:=scalachamp.NewMapOps(keys,func(a,b V)(bool,bool){
        // Actual source toMap selects MapBuilder.addOne, never the
        // immutable duplicate-value reference-equality shortcut.
        return false,false
    })
    if !ok{util.Violation("scoped source dependency Map operations are unavailable")}
    builder,ok:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !ok{util.Violation("scoped source dependency Map builder is unavailable")}
    return builder
}

func newScopedDependencyResults(expected []frontend.AbstractImport,
    occurrences []scopedJoinedDependencyOccurrence,
) *scopedDependencyResults {
    if len(expected)!=len(occurrences) {util.Violation("scoped type check is missing an actual dependency occurrence")}
    builder:=newScopedDependencyMapBuilder[TypeCheckResult]()
    keys:=make([]frontend.AbstractImport,0,len(occurrences))
    for i,occurrence:=range occurrences {
        if equal,known:=scopedDependencyKeyEqual(expected[i],occurrence.key);!known||!equal {
            util.Violation("scoped type check dependency occurrence does not match precomputation")
        }
        // Map0–4 uses compact equality; fifth distinct key promotes
        // through the actual MapBuilderImpl insertion sequence.
        if !builder.Add(occurrence.key,occurrence.result) {
            util.Violation("scoped type check source dependency Map insertion is unavailable")
        }
        keys=append(keys,occurrence.key)
    }
    return &scopedDependencyResults{occurrenceKeys:keys,values:builder.Result()}
}

func (r *scopedDependencyResults) matches(provenance *info.ScopedTypeCheckTaskProvenance) bool {
    if r==nil||provenance==nil||!r.values.Valid(){return false}
    expected:=provenance.Dependencies()
    if len(expected)!=len(r.occurrenceKeys){return false}
    keys:=make(map[frontend.AbstractImport]struct{})
    for i,key:=range expected{
        if equal,known:=scopedDependencyKeyEqual(key,r.occurrenceKeys[i]);!known||!equal{return false}
        keys[key]=struct{}{}
    }
    if len(keys)!=r.values.Len(){return false}
    // Domain admission only, no key hashing, semantic lookups or Go map
    // ordering. All actual map values came from the joined occurrences.
    return r.values.Each(func(entry scopedDependencyMapEntry)bool{
        _,ok:=keys[entry.Key]
        return ok
    })
}

func scopedSuccessfulDependencyMap(successful []scopedSuccessfulDependency) info.ScopedSourceDependencies {
    builder:=newScopedDependencyMapBuilder[info.ExternalTypeInfo]()
    for _,entry:=range successful {
        if !builder.Add(entry.key,entry.owner) {
            util.Violation("scoped successful dependency source Map insertion is unavailable")
        }
    }
    // The immutable source map itself remains the constructor operand.
    // An independently projected native lookup never replaces it.
    return builder.Result()
}
