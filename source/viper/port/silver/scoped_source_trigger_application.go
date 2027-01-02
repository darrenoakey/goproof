// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Triggers.scala29–59; Expression.scala464,823,891,1121,1137;
// GenericTriggerGenerator.scala190–219. Selected actual eligibility,
// fixed List getArgs and application suffix after retained transform.
// No alternate generator, custom hook mutation, or active dispatch.
package silver

// Actual selected fixed Seq(...) getArgs source class/arity. Old and
// LabelledOld forward only to the immediate actual PossibleTrigger.
// FieldAccess has getArgs/withArgs but is not itself default PossibleTrigger.
func scopedSourceTriggerFixedArgsArity(exp Exp,allowField bool)(int,bool){
    if _,known:=sourceTriggerExpressionKeyClass(exp);!known{return 0,false}
    switch x:=exp.(type){
    case *SeqIndex,*MapLookup,*MapContains:return 2,true
    case *SeqLength:return 1,true
    case *FieldAccess:
        if allowField{return 1,true}
    case *Old:
        return scopedSourceTriggerDirectArgsArity(x.Exp())
    case *LabelledOld:
        return scopedSourceTriggerDirectArgsArity(x.Exp())
    }
    return 0,false
}
func scopedSourceTriggerDirectArgsArity(exp Exp)(int,bool){
    if _,known:=sourceTriggerExpressionKeyClass(exp);!known{return 0,false}
    if _,possible:=exp.(PossibleTrigger);!possible{return 0,false}
    switch exp.(type){
    case *SeqIndex,*MapLookup,*MapContains:return 2,true
    case *SeqLength:return 1,true
    default:return 0,false
    }
}

// One actual selected original application occurrence after the
// owner's real possible-trigger PF and getArgs. A false result from
// that original PF is distinct from an unsupported source projection.
type scopedSourceTriggerApplicationPrefix struct{
    self *scopedSourceTriggerApplicationPrefix
    owner *DefaultTriggerGenerationT
    original Exp
    args *scopedSourceTriggerList[Exp]
    arity int
}
func scopedSourceBeginTriggerApplication(owner *DefaultTriggerGenerationT,node Exp)(*scopedSourceTriggerApplicationPrefix,bool,bool){
    if owner==nil||owner!=DefaultTriggerGeneration||owner.Self()!=owner{return nil,false,false}
    if !scopedSourceTriggerCollectorNode(node){return nil,false,false}
    // Actual original custom-orElse-default PF, at this source demand,
    // exactly once. Do not infer true merely from the Go type, or skip
    // a custom false answer. No global hook is installed or changed.
    if !owner.IsPossibleTrigger(node){return nil,false,true}
    arity,known:=scopedSourceTriggerFixedArgsArity(node,true)
    if !known{return nil,false,false}
    // Original source getArgs is a fresh immutable List at the
    // selected cases, not an arbitrary native args slice witness.
    args:=owner.GetArgs(node)
    if len(args)!=arity{return nil,false,false}
    for _,arg:=range args{
        if _,known:=sourceTriggerExpressionKeyClass(arg);!known{return nil,false,false}
    }
    p:=&scopedSourceTriggerApplicationPrefix{owner:owner,original:node,args:sourceTriggerListFromBuilderValues(args),arity:arity}
    p.self=p
    return p,true,true
}
func(p *scopedSourceTriggerApplicationPrefix) bound()bool{
    if p==nil||p.self!=p||p.owner==nil||p.owner!=DefaultTriggerGeneration||p.owner.Self()!=p.owner{return false}
    n,known:=scopedSourceTriggerFixedArgsArity(p.original,true)
    if !known||n!=p.arity{return false}
    i:=0
    for a:=p.args;a!=nil;a=a.tail{
        if _,known:=sourceTriggerExpressionKeyClass(a.head);!known{return false}
        i++
    }
    return i==n
}

// Actual source processedArgs map results. Future selected source
// argument transform must produce these retained List occurrences on
// this exact original application prefix. No ordinary transform
// result is automatically certified or used as a substitute.
type scopedSourceProcessedTriggerArgs struct{
    owner *scopedSourceTriggerApplicationPrefix
    values *scopedSourceTriggerList[Exp]
    extra *scopedSourceTriggerList[*LocalVar]
}
func(p scopedSourceProcessedTriggerArgs) bound()bool{
    if !p.owner.bound(){return false}
    count:=0
    for n:=p.values;n!=nil;n=n.tail{
        if _,known:=sourceTriggerExpressionKeyClass(n.head);!known{return false}
        count++
    }
    if count!=p.owner.arity{return false}
    for n:=p.extra;n!=nil;n=n.tail{if n.head==nil||n.head.Self()!=n.head{return false}}
    return true
}

// Actual selected application suffix after completed argument map.
// Nested bound variables have the source deepCollect result List;
// allRelevantVars retains its source Vector values. The source Set
// iterator feeds two ordered membership predicates for every variable,
// and each qualifying variable is prepended (not deduplicated).
// The existing child reductions have already been evaluated.
// Shared actual processedArgs foreach preserves the independent
// immutable source Set iterator and two membership calls per variable.
func scopedSourceTriggerApplicationCoverage(each func(func(Exp)bool)bool,
    nestedBound *scopedSourceTriggerList[*LocalVar],relevant scopedSourceTriggerNeededVars,
    law *ScopedSourceTriggerLocalVars)(*scopedSourceTriggerList[*LocalVar],bool,bool){
    if each==nil||law==nil||law.ops==nil||!relevant.known(){return nil,false,false}
    nestedValues:=sourceTriggerListValues(nestedBound)
    var covered *scopedSourceTriggerList[*LocalVar]
    containsNested:=false
    if !each(func(arg Exp)bool{
        vars,known:=law.ContainedVariablesExcludingLet(arg)
        if !known{return false}
        return vars.Each(func(v *LocalVar)bool{
            bound,known:=ScopedSourceTriggerLocalVarContains(nestedValues,v)
            if !known{return false}
            if bound{containsNested=true}
            has,known:=ScopedSourceTriggerLocalVarContains(relevant.values,v)
            if !known{return false}
            if has{covered=sourceTriggerListCons(v,covered)}
            return true
        })
    }){return nil,false,false}
    return covered,containsNested,true
}
func scopedSourceFinishTriggerApplication(processed scopedSourceProcessedTriggerArgs,
    nestedBound *scopedSourceTriggerList[*LocalVar],relevant scopedSourceTriggerNeededVars,
    law *ScopedSourceTriggerLocalVars,children scopedSourceTriggerAppChildren)(scopedSourceTriggerAppSeq,bool){
    var no scopedSourceTriggerAppSeq
    if !processed.bound(){return no,false}
    covered,containsNested,known:=scopedSourceTriggerApplicationCoverage(func(f func(Exp)bool)bool{
        for arg:=processed.values;arg!=nil;arg=arg.tail{if !f(arg.head){return false}}
        return true
    },nestedBound,relevant,law)
    if !known{return no,false}
    flattened,known:=children.flatten()
    if !known{return no,false}
    if containsNested||covered==nil{return flattened,true}
    p:=processed.owner
    term:=p.owner.WithArgs(p.original,sourceTriggerListValues(processed.values))
    if _,known:=sourceTriggerExpressionKeyClass(term);!known{return no,false}
    return flattened.append(scopedSourceTriggerApplication{exp:term,covered:covered,extra:processed.extra})
}
func scopedSourceFinishTriggerVectorApplication(processed scopedSourceProcessedTriggerVectorArgs,
    nestedBound *scopedSourceTriggerList[*LocalVar],relevant scopedSourceTriggerNeededVars,
    law *ScopedSourceTriggerLocalVars,children scopedSourceTriggerAppChildren)(scopedSourceTriggerAppSeq,bool){
    var no scopedSourceTriggerAppSeq
    if !processed.bound(){return no,false}
    covered,containsNested,known:=scopedSourceTriggerApplicationCoverage(processed.values.Each,nestedBound,relevant,law)
    if !known{return no,false}
    // Original results.flatten is complete BEFORE withArgs, regardless
    // of whether its actual result collection is List or Vector.
    flattened,known:=children.flatten()
    if !known{return no,false}
    if containsNested||covered==nil{return flattened,true}
    term,known:=scopedSourceTriggerVectorWithArgs(processed)
    if !known{return no,false}
    if _,known:=sourceTriggerExpressionKeyClass(term);!known{return no,false}
    return flattened.append(scopedSourceTriggerApplication{exp:term,covered:covered,extra:processed.extra})
}
