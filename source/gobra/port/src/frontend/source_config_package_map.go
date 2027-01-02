// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra Config.scala:1080–1129 and Source.scala:30–45. Actual
// source NoInput/File/PackageMode immutable Map producer and key traversal.
package frontend

import (
    "fmt"
    "unicode/utf8"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// The admitted source mapping vectors are nonempty fresh results of
// FileMode inputFiles.map or PackageMode getSources. Retain their
// occurrence as an owned source value, not an identity inferred from
// slice length/backing address. No general Source equality claim.
type sourceConfigInputVector struct{values []Source}
type sourceConfigPackageMapping struct{pkg *PackageInfo; sources []Source}
type sourceConfigPackageHeader struct{uniquePath,name,id string; builtin bool}
type sourceConfigPackageMap struct{
    inputs scalachamp.Map[*PackageInfo,*sourceConfigInputVector]
    headers map[*PackageInfo]sourceConfigPackageHeader
}

func sourceConfigPackageKeyOps()(*scalachamp.Ops[*PackageInfo],bool){
    return scalachamp.NewOps(
        func(k *PackageInfo)(uint32,bool){
            if k==nil||!utf8.ValidString(k.ID()){return 0,false}
            // Source PackageInfo.hashCode = java.util.Objects.hash(id).
            return uint32(k.HashCode()),true
        },
        func(a,b *PackageInfo)(bool,bool){
            if a==nil||b==nil||!utf8.ValidString(a.ID())||!utf8.ValidString(b.ID()){return false,false}
            return a.Equals(b),true
        },
        func(a,b *PackageInfo)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
}
func sourceConfigPackageMapOps(keys *scalachamp.Ops[*PackageInfo])(*scalachamp.MapOps[*PackageInfo,*sourceConfigInputVector],bool){
    return scalachamp.NewMapOps(keys,
        func(a,b *sourceConfigInputVector)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
}
func ownSourceConfigPackageMap(m scalachamp.Map[*PackageInfo,*sourceConfigInputVector])*sourceConfigPackageMap{
    headers:=make(map[*PackageInfo]sourceConfigPackageHeader,m.Len())
    if !m.Each(func(e scalachamp.MapEntry[*PackageInfo,*sourceConfigInputVector])bool{
        p:=e.Key
        if p==nil||e.Value==nil||len(e.Value.values)==0{return false}
        headers[p]=sourceConfigPackageHeader{p.UniquePath,p.Name,p.ID(),p.IsBuiltIn}
        return true
    }){util.Violation("source config package map ownership unavailable")}
    return &sourceConfigPackageMap{inputs:m,headers:headers}
}
func buildSourceConfigPackageMap(mappings []sourceConfigPackageMapping)*sourceConfigPackageMap{
    keys,known:=sourceConfigPackageKeyOps()
    if !known{util.Violation("source config package key law unavailable")}
    ops,known:=sourceConfigPackageMapOps(keys)
    if !known{util.Violation("source config package map law unavailable")}
    b,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known{util.Violation("source config package map builder unavailable")}
    for _,m:=range mappings{
        if m.pkg==nil||len(m.sources)==0{util.Violation("source config package mapping unavailable")}
        v:=&sourceConfigInputVector{values:append([]Source(nil),m.sources...)}
        // Actual MapBuilderImpl first retains compact keys, promotes on
        // the fifth distinct key, then applies the real CHAMP builder's
        // duplicate semantics; no reconstructed native key ordering.
        if !b.Add(m.pkg,v){util.Violation("source config package map update unavailable")}
    }
    return ownSourceConfigPackageMap(b.Result())
}

// Existing public Config field is an ordinary projection of the actual
// produced map, pending migration of all its consumers. It is not the
// source iterator or an authority for reconstructing a missing map.
func createConfigWithSourcePackageMap(b BaseConfig,m *sourceConfigPackageMap)Config{
    projection:=make(PackageInputMap,m.inputs.Len())
    if !m.inputs.Each(func(e scalachamp.MapEntry[*PackageInfo,*sourceConfigInputVector])bool{
        projection[e.Key]=append([]Source(nil),e.Value.values...)
        return true
    }){util.Violation("source config package map projection unavailable")}
    result:=createConfig(b,projection)
    result.sourcePackageInputs=m
    return result
}

// Exact projection checks for the actual source constructors, whose
// native Source values are FileSource and FromFileSource. A retained
// Path pointer must be the very same native object; do not substitute
// name rendering or filesystem/provider equality.
func sameSourceConfigInputProjection(a,b Source)bool{
    switch x:=a.(type){
    case FileSource:
        y,ok:=b.(FileSource);return ok&&x.Filename==y.Filename
    case FromFileSource:
        y,ok:=b.(FromFileSource);return ok&&x.Path==y.Path&&x.Content==y.Content&&x.Builtin==y.Builtin
    default:return false
    }
}

// Actual Config.packageInfoInputMap.keys iterator. Selected suite must
// use this retained source map, never sorted/native iteration. Verify
// the still-public native projection and retained source key headers
// have not been replaced or changed since actual construction.
func (c Config) ScopedSourcePackageKeys()([]*PackageInfo,bool){
    m:=c.sourcePackageInputs
    if m==nil||!m.inputs.Valid()||len(c.PackageInfoInputMap)!=m.inputs.Len(){return nil,false}
    keys:=make([]*PackageInfo,0,m.inputs.Len())
    if !m.inputs.Each(func(e scalachamp.MapEntry[*PackageInfo,*sourceConfigInputVector])bool{
        p:=e.Key
        h,known:=m.headers[p]
        if !known||p==nil||h!=(sourceConfigPackageHeader{p.UniquePath,p.Name,p.ID(),p.IsBuiltIn}){return false}
        projected,found:=c.PackageInfoInputMap[p]
        if !found||e.Value==nil||len(projected)!=len(e.Value.values){return false}
        for i,s:=range e.Value.values{
            if !sameSourceConfigInputProjection(s,projected[i]){return false}
        }
        keys=append(keys,p)
        return true
    }){return nil,false}
    return keys,true
}


// Actual source Config.packageInfoInputMap.apply for selected source
// consumers. The original Config is immutable; admit the still-public
// native projection first, then perform the actual retained source Map
// lookup on its original key law. A fresh native slice is a read-only
// projection, not a new source Vector occurrence.
type scopedSourceConfigInputsUnavailable struct{stage string}
func (e scopedSourceConfigInputsUnavailable) Error()string{return "scoped source Config inputs unavailable: "+e.stage}
func (c Config) RequireScopedSourcePackageInputs(pkg *PackageInfo)[]Source{
    if pkg==nil||!utf8.ValidString(pkg.ID()){panic(scopedSourceConfigInputsUnavailable{"package key domain"})}
    if _,known:=c.ScopedSourcePackageKeys();!known{panic(scopedSourceConfigInputsUnavailable{"actual retained package map projection"})}
    value,found,known:=c.sourcePackageInputs.inputs.Get(pkg)
    if !known{panic(scopedSourceConfigInputsUnavailable{"source Map.apply"})}
    if !found{
        // Source PackageInfo overrides hashCode using Objects.hash(id)
        // and inherits Object.toString. Its key's diagnostic is exact.
        panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: viper.gobra.frontend.PackageInfo@%x",uint32(pkg.HashCode()))))
    }
    if value==nil{panic(scopedSourceConfigInputsUnavailable{"source Map.apply value"})}
    return append([]Source(nil),value.values...)
}
