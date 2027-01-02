// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// StatsCollector.scala66–85,115–128,473–478. Actual source JSON
// interpolation and retained TrieMap/Set order. The actual collector
// read lock must cover the whole reader, no mutable Set escape.
package reporting

import (
    "fmt"
    "strings"
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
)

func (v *sourceStatsViperMemberEntry) asJSON(p string) string {
	return statsStripMargin(fmt.Sprintf(`%[1]s{
|%[2]s"name": "%[3]s",
|%[2]s"taskName": "%[4]s",
|%[2]s"time": %[5]d,
|%[2]s"nodeType": "%[6]s",
|%[2]s"success": %[7]t,
|%[2]s"cached": %[8]t,
|%[2]s"fromImport": %[9]t,
|%[2]s"hasBody": %[10]t,
|%[2]s"verified": %[11]t
|%[1]s}`, p, p+statsIndent, v.memberName, v.taskName, v.time, v.nodeType, v.success, v.cached, v.fromImport, v.hasBody, v.verified))
}

func (e *sourceStatsGobraMemberEntry) asJSON(p string)string{
    pp:=p+statsIndent
    ppp:=pp+statsIndent
    // Source viperMembers.values.map(_.asJson(...)) before invoking
    // dependencies; both use the actual retained source collections.
    var viperMembers []string
    for _,v:=range e.viperValues(){viperMembers=append(viperMembers,v.asJSON(ppp))}
    deps,known:=e.dependencies()
    if !known{panic(sourceStatsIndexUnavailable{"JSON dependencies"})}
    // Actual Set.map to rendered dependency-ID strings, same source
    // factory. A singleton batch produces one map result per entry;
    // dedup occurs only through the result Set's value law/order,
    // not by preprojecting member IDs into a native map.
    mapped,known:=scalachamp.FlatMap(deps,e.owner.dependencies.ops,func(member *sourceStatsGobraMemberEntry)(scalachamp.Batch[string],bool){
        rendered:=ppp+`"`+member.info.ID()+`"`
        if !utf8.ValidString(rendered){return scalachamp.Batch[string]{},false}
        return scalachamp.Values([]string{rendered}),true
    })
    if !known{panic(sourceStatsIndexUnavailable{"JSON dependency Set.map"})}
    var dependencies []string
    if !mapped.Each(func(rendered string)bool{dependencies=append(dependencies,rendered);return true}){
        panic(sourceStatsIndexUnavailable{"JSON dependency iterator"})
    }
	info := e.info
	// The source interpolates fields directly without JSON escaping.
	return statsStripMargin(fmt.Sprintf(`%[1]s{
|%[2]s"id": "%[3]s",
|%[2]s"pkgId": "%[4]s",
|%[2]s"pkg": "%[5]s",
|%[2]s"name": "%[5]s.%[6]s",
|%[2]s"args": "%[7]s",
|%[2]s"nodeType": "%[8]s",
|%[2]s"trusted": %[9]t,
|%[2]s"abstract": %[10]t,
|%[2]s"viperMembers": [
|%[11]s
|%[2]s],
|%[2]s"dependencies": [
|%[12]s
|%[2]s]
|%[1]s}`, p, pp, info.ID(), info.PkgID, info.Pkg, info.MemberName, info.Args, info.NodeType,
		info.IsTrusted, info.IsAbstractAndNotImported, strings.Join(viperMembers, ",\n"), strings.Join(dependencies, ",\n")))
}
func (m *sourceStatsMemberIndexes) jsonReport()string{
    var members []string
    for _,member:=range m.memberValues(){members=append(members,member.asJSON(statsIndent))}
    return statsStripMargin("[\n|"+strings.Join(members,", \n")+"\n|]")
}
