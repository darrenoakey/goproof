// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// StatsCollector.scala483–502: actual retained source warning producer.
// The future actual source caller supplies Config's retained package
// keys (same original map iterator) and holds the actual collector
// read lock throughout. Return only immutable String projection, not
// any Set of mutable GobraMemberEntry objects.
package reporting

import (
    "unicode/utf8"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
)

func (m *sourceStatsMemberIndexes) messagesAboutDependencies(pkgID string,packageKeys []*sourcebase.PackageInfo)[]string{
    // Original outer memberMap.values.filter, before dependencies().
    var selected []*sourceStatsGobraMemberEntry
    for _,member:=range m.memberValues(){
        if member.info.PkgID==pkgID{selected=append(selected,member)}
    }
    var messages []string
    for _,member:=range selected{
        name:=member.info.Pkg+"."+member.info.MemberName+member.info.Args
        deps,known:=member.dependencies()
        if !known{panic(sourceStatsIndexUnavailable{"warning dependencies"})}
        // Original per-member Set.flatMap yields an actual immutable
        // String Set (same Set/HashSet factory as dependency source).
        // Trusted takes precedence over abstract, then the actual
        // nonEmpty and package keys.exists predicate, never guessed.
        warnings,known:=scalachamp.FlatMap(deps,m.dependencies.ops,func(dep *sourceStatsGobraMemberEntry)(scalachamp.Batch[string],bool){
            info:=dep.info
            var warning string
            switch{
            case info.IsTrusted:
                warning="Member "+name+" depends on trusted member "+info.Pkg+"."+info.MemberName+info.Args+"\n"
            case info.IsAbstractAndNotImported:
                warning="Member "+name+" depends on abstract member "+info.Pkg+"."+info.MemberName+info.Args+"\n"
            default:
                if len(packageKeys)==0{return scalachamp.Values([]string(nil)),true}
                for _,pkg:=range packageKeys{
                    if pkg==nil{return scalachamp.Batch[string]{},false}
                    if pkg.ID()==info.PkgID{return scalachamp.Values([]string(nil)),true}
                }
                warning="Depending on imported package that is not verified: "+info.PkgID
            }
            if !utf8.ValidString(warning){return scalachamp.Batch[string]{},false}
            return scalachamp.Values([]string{warning}),true
        })
        if !known{panic(sourceStatsIndexUnavailable{"warning Set.flatMap"})}
        if !warnings.Each(func(w string)bool{messages=append(messages,w);return true}){
            panic(sourceStatsIndexUnavailable{"warning Set iterator"})
        }
    }
    // The source Iterable.flatMap completes before .toSet, which
    // uses the generic immutable Set factory. Preserve resulting
    // warning iteration order, including actual compact promotion.
    b,known:=scalachamp.NewBuilder(m.dependencies.ops,scalachamp.SetFactory)
    if !known||!b.AddValues(messages){panic(sourceStatsIndexUnavailable{"warnings.toSet"})}
    var result []string
    if !b.Result().Each(func(w string)bool{result=append(result,w);return true}){
        panic(sourceStatsIndexUnavailable{"warnings.iterator"})
    }
    return result
}
