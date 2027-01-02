// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned StatsCollector.scala59,61,204–237. Actual retained ordered
// member/reverse/nested Viper maps and source addResult producer.
// Dormant: the future selected collector allocates this state instead
// of native result indexes and routes its actual events/reads here.
package reporting

import "gobra-direct/util"

type sourceStatsIndexUnavailable struct{stage string}
func (e sourceStatsIndexUnavailable) Error()string{return "scoped Stats source index unavailable: "+e.stage}

type sourceStatsGobraMemberEntry struct{
    info GobraMemberInfo
    viperMembers *sourceStatsTrieMap[*sourceStatsViperMemberEntry]
    owner *sourceStatsMemberIndexes // source enclosing collector context, not product
}
type sourceStatsMemberIndexes struct{
    dependencies *sourceStatsDependencyDomain
    memberMap *sourceStatsTrieMap[*sourceStatsGobraMemberEntry]
    viperMemberNameGobraMemberMap *sourceStatsTrieMap[*sourceStatsGobraMemberEntry]
}
func newSourceStatsMemberIndexes()*sourceStatsMemberIndexes{
    deps:=newSourceStatsDependencyDomain()
    if deps==nil{panic(sourceStatsIndexUnavailable{"dependency Set domain"})}
    return &sourceStatsMemberIndexes{deps,newSourceStatsTrieMap[*sourceStatsGobraMemberEntry](),
        newSourceStatsTrieMap[*sourceStatsGobraMemberEntry]()}
}

// Caller holds the eventual actual collector result-index lock, just as
// existing addResult. Map get/put corresponds to the successful source
// linearization, including the actual partial effects before a source
// Violation. No rollback, reorder or dual write to a native map.
func (m *sourceStatsMemberIndexes) addResult(info GobraMemberInfo,viper *sourceStatsViperMemberEntry){
    if m==nil||m.dependencies==nil||viper==nil||viper.dependencies.domain!=m.dependencies{
        panic(sourceStatsIndexUnavailable{"actual collector member result owner"})
    }
    gobraID:=info.ID()
    existing,found,known:=m.memberMap.get(gobraID)
    if !known{panic(sourceStatsIndexUnavailable{"memberMap.get"})}
    if found{
        if existing==nil||existing.owner!=m{panic(sourceStatsIndexUnavailable{"memberMap owner"})}
        previous,hadViper,known:=existing.viperMembers.get(viper.id)
        if !known{panic(sourceStatsIndexUnavailable{"viperMembers.get"})}
        if hadViper{
            // First mutate shared nested Viper map, then compute new
            // abstract flag and check original trusted/nodeType guards.
            // Existing reverse entries keep their old GobraMemberInfo
            // but the very same mutated nested map.
            merged,known:=sourceStatsMergeViperMember(previous,viper)
            if !known{panic(sourceStatsIndexUnavailable{"nested Viper result merge"})}
            if _,_,known:=existing.viperMembers.put(viper.id,merged);!known{
                panic(sourceStatsIndexUnavailable{"viperMembers.put merge"})
            }
        }else{
            if _,_,known:=existing.viperMembers.put(viper.id,viper);!known{
                panic(sourceStatsIndexUnavailable{"viperMembers.put"})
            }
        }
        newAbstract:=existing.info.IsAbstractAndNotImported||info.IsAbstractAndNotImported
        util.ViolationCondition(existing.info.IsTrusted==info.IsTrusted,func()string{
            return "Same members with different trusted declarations found: \n "+gobraID
        })
        util.ViolationCondition(existing.info.NodeType==info.NodeType,func()string{
            return "Same members with different node types found: \n "+gobraID
        })
        // Actual existing.copy(info=existing.info.copy(...)).
        updatedInfo:=existing.info
        updatedInfo.IsAbstractAndNotImported=newAbstract
        replacement:=&sourceStatsGobraMemberEntry{updatedInfo,existing.viperMembers,m}
        if _,_,known:=m.memberMap.put(gobraID,replacement);!known{
            panic(sourceStatsIndexUnavailable{"memberMap.put copy"})
        }
    }else{
        members:=newSourceStatsTrieMap[*sourceStatsViperMemberEntry]()
        if _,_,known:=members.put(viper.id,viper);!known{
            panic(sourceStatsIndexUnavailable{"new Viper member TrieMap"})
        }
        entry:=&sourceStatsGobraMemberEntry{info,members,m}
        if _,_,known:=m.memberMap.put(gobraID,entry);!known{
            panic(sourceStatsIndexUnavailable{"memberMap.put new"})
        }
    }
    // Original reverse lookup occurs only AFTER the member map put.
    otherMember,found,known:=m.viperMemberNameGobraMemberMap.get(viper.id)
    if !known{panic(sourceStatsIndexUnavailable{"reverse map get"})}
    if found{
        if otherMember==nil||otherMember.owner!=m{panic(sourceStatsIndexUnavailable{"reverse map owner"})}
        if otherMember.info.ID()!=gobraID{
            util.Violation("Viper method corresponds to multiple gobra methods: "+viper.id+":\n "+otherMember.info.ID()+" \n"+gobraID)
        }
    }else{
        // Actual memberMap.apply(gobraMemberInfo.id) after put, not
        // a second construction or the prior existing member.
        member,found,known:=m.memberMap.get(gobraID)
        if !known||!found||member==nil{panic(sourceStatsIndexUnavailable{"memberMap.apply after put"})}
        if _,_,known:=m.viperMemberNameGobraMemberMap.put(viper.id,member);!known{
            panic(sourceStatsIndexUnavailable{"reverse map put"})
        }
    }
}
