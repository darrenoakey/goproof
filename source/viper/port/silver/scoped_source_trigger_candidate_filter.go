// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala generateTriggerSetGroups 96-132.
// Selected retained List continuation; no active generator dispatch.
package silver

// Original nested exists, in term-list order, with short circuit.
// hasSubnode is structural strict-subterm, not pointer inequality.
func sourceTriggerCandidateRedundant(candidate *scopedSourceTriggerCandidate)(bool,bool){
    if !candidate.bound(){return false,false}
    for a:=candidate.terms;a!=nil;a=a.tail{
        for b:=candidate.terms;b!=nil;b=b.tail{
            found,known:=ScopedSourceTriggerHasSubnode(a.head,b.head)
            if !known||found{return found,known}
        }
    }
    return false,true
}

// Original pair1 != pair2, then independent Seq.toSet equality, then
// trigger1.exps.forall(exp1 => trigger2.exps.exists(...)) in order.
func sourceTriggerCandidateSubsumed(left,right *scopedSourceTriggerCandidate,
    law *ScopedSourceTriggerLocalVarSeqLaw)(bool,bool){
    same,known:=sourceTriggerCandidateEqual(left,right)
    if !known||same{return false,known}
    same,known=law.IndependentSeqToSetsEqual(sourceTriggerListValues(left.extra),sourceTriggerListValues(right.extra))
    if !known||!same{return false,known}
    for a:=left.terms;a!=nil;a=a.tail{
        found:=false
        for b:=right.terms;b!=nil;b=b.tail{
            match,known:=ScopedSourceTriggerHasSubnode(b.head,a.head)
            if !known{return false,false}
            if match{found=true;break}
        }
        if !found{return false,true}
    }
    return true,true
}

// Original filterNot preserves maximal retained suffix, distinct
// strictly materializes the complete filtered list first, then
// filterNot compares candidates against the *pre-distinct* list.
func scopedSourceFilterTriggerCandidates(candidates *scopedSourceTriggerList[*scopedSourceTriggerCandidate],
    law *ScopedSourceTriggerLocalVarSeqLaw)(*scopedSourceTriggerList[*scopedSourceTriggerCandidate],bool){
    if law==nil||law.ops==nil{return nil,false}
    filtered,known:=sourceTriggerListFilter(candidates,func(c *scopedSourceTriggerCandidate)(bool,bool){
        redundant,known:=sourceTriggerCandidateRedundant(c)
        return !redundant,known
    })
    if !known{return nil,false}
    unique,known:=sourceTriggerCandidatesDistinct(filtered)
    if !known{return nil,false}
    return sourceTriggerListFilter(unique,func(left *scopedSourceTriggerCandidate)(bool,bool){
        for right:=filtered;right!=nil;right=right.tail{
            subsumed,known:=sourceTriggerCandidateSubsumed(left,right.head,law)
            if !known{return false,false}
            if subsumed{return false,true}
        }
        return true,true
    })
}

// Actual selected initial source continuation. Empty applications
// returns canonical Nil; otherwise original build covering with Nil
// current/extra followed by the exact two filters. Group/partition/
// sort remain separate, so this is not a completed generator result.
func scopedSourceTriggerCandidatesToUse(p *scopedSourceQuantifierTriggerPrefix)(*scopedSourceTriggerList[*scopedSourceTriggerCandidate],bool){
    if !p.bound(){return nil,false}
    apps,known:=scopedSourceCollectTriggerApplications(p)
    if !known{return nil,false}
    empty,known:=apps.isEmpty()
    if !known{return nil,false}
    if empty{return nil,true}
    vars,known:=scopedSourceTriggerNeededFromMapped(p.vars)
    if !known{return nil,false}
    candidates,known:=scopedSourceBuildTriggersCovering(vars,apps,nil,nil,p.sequence)
    if !known{return nil,false}
    return scopedSourceFilterTriggerCandidates(candidates,p.sequence)
}
