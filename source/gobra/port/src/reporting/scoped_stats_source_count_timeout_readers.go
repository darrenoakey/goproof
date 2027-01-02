// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// StatsCollector.scala398–429,445–461. Actual retained source indexes
// count and timeout readers; future selected collector holds its real
// result-index read lock over each original reader. No native fallback.
package reporting

func (m *sourceStatsMemberIndexes) memberValues()[]*sourceStatsGobraMemberEntry{
    values,known:=m.memberMap.snapshot()
    if !known{panic(sourceStatsIndexUnavailable{"memberMap.values"})}
    var result []*sourceStatsGobraMemberEntry
    if !values.each(func(_ string,member *sourceStatsGobraMemberEntry)bool{
        if member==nil||member.owner!=m{return false}
        result=append(result,member);return true
    }){panic(sourceStatsIndexUnavailable{"memberMap.values owner"})}
    return result
}
func (e *sourceStatsGobraMemberEntry) viperValues()[]*sourceStatsViperMemberEntry{
    values,known:=e.viperMembers.snapshot()
    if !known{panic(sourceStatsIndexUnavailable{"viperMembers.values"})}
    var result []*sourceStatsViperMemberEntry
    if !values.each(func(_ string,viper *sourceStatsViperMemberEntry)bool{
        if viper==nil||viper.dependencies.domain!=e.owner.dependencies{return false}
        result=append(result,viper);return true
    }){panic(sourceStatsIndexUnavailable{"viperMembers.values owner"})}
    return result
}
// Source exists stops its readonly snapshot iterator immediately at the
// first true predicate, unlike materializing all values before the test.
func (e *sourceStatsGobraMemberEntry) viperExists(p func(*sourceStatsViperMemberEntry)bool)bool{
    values,known:=e.viperMembers.snapshot()
    if !known{panic(sourceStatsIndexUnavailable{"viperMembers.values.exists"})}
    found:=false
    values.each(func(_ string,viper *sourceStatsViperMemberEntry)bool{
        if viper==nil||viper.dependencies.domain!=e.owner.dependencies{
            panic(sourceStatsIndexUnavailable{"viperMembers.values exists owner"})
        }
        found=p(viper)
        return !found
    })
    return found
}
func (m *sourceStatsMemberIndexes) allViperValues()[]*sourceStatsViperMemberEntry{
    // Source memberMap.values.flatMap(_.viperMembers.values) before
    // count: outer snapshot first, nested snapshots in encounter order.
    var result []*sourceStatsViperMemberEntry
    for _,member:=range m.memberValues(){result=append(result,member.viperValues()...)}
    return result
}
func (m *sourceStatsMemberIndexes) numberOfCachedViperMembers()int{
    var n int32
    for _,viper:=range m.allViperValues(){if viper.cached{n++}}
    return int(n)
}
func (m *sourceStatsMemberIndexes) numberOfCacheableViperMembers()int{
    var n int32
    for _,viper:=range m.allViperValues(){if viper.hasBody&&viper.nodeType==ViperMethod{n++}}
    return int(n)
}

func (m *sourceStatsMemberIndexes) nonImportedMembers(requireVerified bool)[]*sourceStatsGobraMemberEntry{
    var result []*sourceStatsGobraMemberEntry
    for _,member:=range m.memberValues(){
        // Actual nested values.exists, preserving short circuit.
        if member.viperExists(func(viper *sourceStatsViperMemberEntry)bool{
            return !viper.fromImport&&(!requireVerified||viper.verified)
        }){result=append(result,member)}
    }
    return result
}
func (m *sourceStatsMemberIndexes) numberOfVerifiableMembers()int{
    var n int32
    for _,member:=range m.nonImportedMembers(false){
        switch member.info.NodeType{
        case GobraMethodDeclaration,GobraFunctionDeclaration,GobraMethodSignature:n++
        }
    }
    return int(n)
}
func (m *sourceStatsMemberIndexes) numberOfSpecifiedMembers()int{
    var n int32
    for _,member:=range m.nonImportedMembers(true){if member.info.HasSpecification{n++}}
    return int(n)
}
func (m *sourceStatsMemberIndexes) numberOfSpecifiedMembersWithAssumptions()int{
    var filtered []*sourceStatsGobraMemberEntry
    for _,member:=range m.nonImportedMembers(true){
        if member.info.IsAbstractAndNotImported||member.info.IsTrusted{filtered=append(filtered,member)}
    }
    var n int32
    for _,member:=range filtered{if member.info.HasSpecification{n++}}
    return int(n)
}

func (m *sourceStatsMemberIndexes) timeoutMembers(eligible func(*sourceStatsViperMemberEntry)bool)[]*sourceStatsGobraMemberEntry{
    var result []*sourceStatsGobraMemberEntry
    for _,member:=range m.memberValues(){
        if member.viperExists(func(viper *sourceStatsViperMemberEntry)bool{
            return eligible(viper)&&!viper.fromImport&&!viper.verified&&viper.hasBody
        }){result=append(result,member)}
    }
    return result
}
func sourceStatsTimeoutErrors(members []*sourceStatsGobraMemberEntry)[]*TimeoutError{
    // Actual filter of all members before map(timeoutError).toList.
    var result []*TimeoutError
    for _,member:=range members{
        result=append(result,NewTimeoutError("The verification of member "+member.info.ID()+" did not terminate"))
    }
    return result
}
func (m *sourceStatsMemberIndexes) timeoutErrors(taskName string)[]*TimeoutError{
    return sourceStatsTimeoutErrors(m.timeoutMembers(func(viper *sourceStatsViperMemberEntry)bool{
        return viper.taskName==taskName
    }))
}
// Actual unfinished-task query has first condition typeInfos.contains,
// not a guessed finished result or terminal receipt. Future selected
// collector supplies its own retained holder map at the actual reader.
func (s *StatsCollector) sourceTimeoutErrorsForNonFinishedTasks(m *sourceStatsMemberIndexes)[]*TimeoutError{
    return sourceStatsTimeoutErrors(m.timeoutMembers(func(viper *sourceStatsViperMemberEntry)bool{
        _,active:=s.typeInfos.Load(viper.taskName)
        return active
    }))
}
