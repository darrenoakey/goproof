// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra Config.scala:1139–1162. Actual recursive source Config
// package map groupBy/transform/filter source producer.
package frontend

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Actual source mapped Tuple2(Source,PackageInfo) occurs once per
// successful source. It is only grouped/projected here, never compared
// by tuple reference or hash; no general tuple carrier is claimed.
type sourceRecursiveConfigPair struct{src Source;pkg *PackageInfo}
func sourceConfigNamesContain(names []string,name string)(bool,bool){
    // Source List.contains stops at the first equal String. Malformed
    // native strings are unknown only at an actual comparison demand.
    for _,n:=range names{
        if !utf8.ValidString(n)||!utf8.ValidString(name){return false,false}
        if n==name{return true,true}
    }
    return false,true
}

func buildRecursiveSourceConfigPackageMap(pairs []sourceRecursiveConfigPair,include,exclude []string)*sourceConfigPackageMap{
    keys,known:=sourceConfigPackageKeyOps()
    if !known{util.Violation("source recursive config key law unavailable")}
    groupedOps,known:=scalachamp.NewMapOps(keys,
        // Vector groupBy emits distinct final keys. No fabricated
        // native slice reference identity if this law is ever demanded.
        func(a,b []sourceRecursiveConfigPair)(bool,bool){return false,false})
    if !known{util.Violation("source recursive config group map law unavailable")}
    grouped,known:=scalachamp.GroupByVector(pairs,groupedOps,func(p sourceRecursiveConfigPair)(*PackageInfo,bool){
        return p.pkg,p.pkg!=nil
    })
    if !known{util.Violation("source recursive config groupBy unavailable")}
    ops,known:=sourceConfigPackageMapOps(keys)
    if !known{util.Violation("source recursive config transform map law unavailable")}
    transformed,_,known:=scalachamp.MapTransform(grouped,ops,
        func(_ *PackageInfo,values []sourceRecursiveConfigPair)(*sourceConfigInputVector,bool){
            if len(values)==0{return nil,false}
            projected:=make([]Source,0,len(values))
            for _,p:=range values{projected=append(projected,p.src)}
            // Actual nonempty Vector.map(_._1) allocates a fresh vector.
            return &sourceConfigInputVector{values:projected},true
        },
        func(a *sourceConfigInputVector,b []sourceRecursiveConfigPair)(bool,bool){
            if a==nil||len(b)==0{return false,false}
            return false,true
        },
        func(a []sourceRecursiveConfigPair,b *sourceConfigInputVector)(bool,bool){
            if len(a)==0||b==nil{return false,false}
            return false,true
        })
    if !known{util.Violation("source recursive config Map.transform unavailable")}
    selected,known:=transformed.Filter(func(e scalachamp.MapEntry[*PackageInfo,*sourceConfigInputVector])(bool,bool){
        if len(include)!=0{
            found,known:=sourceConfigNamesContain(include,e.Key.Name)
            if !known||!found{return found,known}
        }
        found,known:=sourceConfigNamesContain(exclude,e.Key.Name)
        return !found,known
    },false)
    if !known{util.Violation("source recursive config package filter unavailable")}
    // Original distinct second Map.filter; do not fuse this into the
    // preceding package-name predicate or rebuild a compact map.
    nonEmpty,known:=selected.Filter(func(e scalachamp.MapEntry[*PackageInfo,*sourceConfigInputVector])(bool,bool){
        if e.Value==nil{return false,false}
        return len(e.Value.values)!=0,true
    },false)
    if !known{util.Violation("source recursive config nonempty filter unavailable")}
    return ownSourceConfigPackageMap(nonEmpty)
}
