// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Expressions.scala 384-415. Actual selected default source generator
// groups, strict outer/extra List.map, and first find without extras.
// Extra-bearing only selection uses actual quantifier lazy purity and
// fitting Vector0/1 ++ retained nonempty List.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

type scopedSourceQuantifierTriggerGroup struct{
    source *scopedSourceTriggerGroup
    declarations *scopedSourceTriggerList[*LocalVarDecl]
}

// Actual Expressions.generateTriggerGroups: execute retained original
// prefix through candidate generation, filter and group/sort, then map
// every group and every extra variable in order. Each declaration is
// freshly constructed with source default metadata, even if a later
// find chooses an empty-extra group. No active ordinary dispatch.
func scopedSourceGenerateQuantifierTriggerGroups(p *scopedSourceQuantifierTriggerPrefix)(*scopedSourceTriggerList[*scopedSourceQuantifierTriggerGroup],bool){
    if !p.bound(){return nil,false}
    candidates,known:=scopedSourceTriggerCandidatesToUse(p)
    if !known{return nil,false}
    groups,known:=scopedSourceGroupTriggerCandidates(candidates)
    if !known{return nil,false}
    var results []*scopedSourceQuantifierTriggerGroup
    for cell:=groups;cell!=nil;cell=cell.tail{
        group:=cell.head
        if group==nil{return nil,false}
        var decls []*LocalVarDecl
        for n:=group.extra;n!=nil;n=n.tail{
            v:=n.head
            if v==nil||v.Self()!=v{return nil,false}
            name:=v.Name()
            typ:=v.Typ()
            decls=append(decls,NewLocalVarDecl(name,typ,NoPosition,NoInfo,NoTrafos))
        }
        mapped:=sourceTriggerListFromBuilderValues(decls)
        results=append(results,&scopedSourceQuantifierTriggerGroup{group,mapped})
    }
    return sourceTriggerListFromBuilderValues(results),true
}

// Actual Some(tuple of original variable Seq and retained source
// triggers List) for the first group whose declaration List is Nil.
// Nil,false denotes unavailable, not Scala None. Nil,true is the
// actual empty gen result only.
type scopedSourceQuantifierTriggerSelection struct{
    variables ScopedSourceQuantifierDeclVector
    group *scopedSourceTriggerGroup
}

func scopedSourceSelectQuantifierTriggerSet(p *scopedSourceQuantifierTriggerPrefix,
    groups *scopedSourceTriggerList[*scopedSourceQuantifierTriggerGroup])(*scopedSourceQuantifierTriggerSelection,bool){
    if !p.bound(){return nil,false}
    if groups==nil{return nil,true}
    for g:=groups;g!=nil;g=g.tail{
        if g.head==nil||g.head.source==nil{return nil,false}
        if g.head.declarations==nil{
            vars,_,known:=ScopedSourceReadQuantifierVectors(p.quantifier)
            if !known{return nil,false}
            return &scopedSourceQuantifierTriggerSelection{vars,g.head.source},true
        }
    }
    // Original remaining branch demands the same existing quantifier
    // lazy isPure exactly once, after the first unsuccessful find.
    // Only the actual selected completed collector supplies groups:
    // its admitted classes match Expressions.isPure (quantifier/body,
    // unary/binary, Let body, Asserting body, conditional/inhale-exhale,
    // literal/location/local/SeqExp/MapExp). No extension callback.
    var pure bool
    if scopedSourceLowerQuantifierMarked(p.quantifier){
        var known bool
        pure,known=sourceQuantifiedPure(p.quantifier)
        if !known{return nil,false}
    }else{
        pure=p.quantifier.IsPure()
    }
    if pure{
        first:=groups.head
        vars,_,known:=ScopedSourceReadQuantifierVectors(p.quantifier)
        if !known{return nil,false}
        combined,known:=sourceTriggerAppendExtraDeclarations(vars,first.declarations)
        if !known{return nil,false}
        return &scopedSourceQuantifierTriggerSelection{combined,first.source},true
    }
    // Original impure branch repeats find rather than assuming its
    // prior answer. No extra variables for quantified permissions.
    for g:=groups;g!=nil;g=g.tail{
        if g.head==nil||g.head.source==nil{return nil,false}
        if g.head.declarations==nil{
            vars,_,known:=ScopedSourceReadQuantifierVectors(p.quantifier)
            if !known{return nil,false}
            return &scopedSourceQuantifierTriggerSelection{vars,g.head.source},true
        }
    }
    return nil,true
}

func scopedSourceGenerateQuantifierTriggerSet(q QuantifiedExp,tg TriggerGeneration)(*scopedSourceQuantifierTriggerSelection,bool){
    prefix,known:=scopedSourceBeginQuantifierTriggerGroups(q,tg)
    if !known{return nil,false}
    groups,known:=scopedSourceGenerateQuantifierTriggerGroups(prefix)
    if !known{return nil,false}
    return scopedSourceSelectQuantifierTriggerSet(prefix,groups)
}

// Actual source exp.variables ++ extraVariables. Nonempty List has
// unknown knownSize, so Vector.appendedAll dispatches to the strict
// builder (existing Vector then List). A fitting nonempty result has
// a fresh Vector1 occurrence. No native slice identity inference.
func sourceTriggerAppendExtraDeclarations(vars ScopedSourceQuantifierDeclVector,
    extra *scopedSourceTriggerList[*LocalVarDecl])(ScopedSourceQuantifierDeclVector,bool){
    if !vars.matches(vars.values){return ScopedSourceQuantifierDeclVector{},false}
    if extra==nil{return vars,true}
    values:=append([]*LocalVarDecl(nil),vars.values...)
    for n:=extra;n!=nil;n=n.tail{
        if n.head==nil||n.head.Self()!=n.head||len(values)>=32{return ScopedSourceQuantifierDeclVector{},false}
        values=append(values,n.head)
    }
    if vars.lowerMarked{
        result,known:=sourcewritervec.AppendIterableResult(vars.lower,sourceTriggerListValues(extra))
        if !known{return ScopedSourceQuantifierDeclVector{},false}
        return ScopedSourceQuantifierDeclFromLower(result)
    }
    return ScopedSourceQuantifierDeclVector{id:scopedSourceOutlineMappedId(len(values)),values:values},true
}
