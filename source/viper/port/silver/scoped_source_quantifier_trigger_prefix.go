// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Expressions.scala382–387 generateTriggerGroups argument prefix;
// Triggers.scala97–107 actual DefaultTriggerGeneration singleton.
// Selected retained quantifier Vector source bridge only. No generator
// dispatch, trigger group result, or verification outcome.
package silver

import(
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
)

// The actual mapped variables are a fresh Vector1 (or canonical
// Vector0). Their originating declaration vector stays retained;
// LocalVarDecl and LocalVar are distinct concrete source classes.
type scopedSourceTriggerMappedVars struct{
    original ScopedSourceQuantifierDeclVector
    id *scopedSourceOutlineVectorId
    values []*LocalVar
    lower sourcewritervec.SourceWriterEffectVector[*LocalVar]
    lowerMarked bool
}

// One actual source generateTriggerGroups prefix. The Default generator
// is the already supplied actual receiver, never a newly initialized
// substitute; its original nextUniqueId state stays on that object.
// The private key-law capability is shared by both collection consumers.
type scopedSourceQuantifierTriggerPrefix struct{
    self *scopedSourceQuantifierTriggerPrefix
    quantifier QuantifiedExp
    generator *DefaultTriggerGenerationT
    vars scopedSourceTriggerMappedVars
    triggers ScopedSourceQuantifierTriggerVector
    body Exp
    contained *ScopedSourceTriggerLocalVars
    sequence *ScopedSourceTriggerLocalVarSeqLaw
}

func scopedSourceBeginQuantifierTriggerGroups(q QuantifiedExp,tg TriggerGeneration)(*scopedSourceQuantifierTriggerPrefix,bool){
    // The Scala default parameter is the already evaluated original
    // object. Reject any different generator before source demands.
    actual,ok:=tg.(*DefaultTriggerGenerationT)
    if !ok||actual==nil||actual!=DefaultTriggerGeneration||actual.Self()!=actual{return nil,false}
    declarations,triggers,known:=ScopedSourceReadQuantifierVectors(q)
    if !known{return nil,false}
    // Actual source exp.variables.map(_.localVar), each declaration
    // callback once in order. No early substitute/default LocalVar.
    mapped,known:=scopedSourceMapQuantifierLocalVars(declarations)
    if !known{return nil,false}
    // Second source call argument, after the variable Vector map.
    body:=q.Exp()
    if !sourceTriggerPrefixBodyOwner(body){return nil,false}
    contained,known:=NewScopedSourceTriggerLocalVars()
    if !known{return nil,false}
    p:=&scopedSourceQuantifierTriggerPrefix{
        quantifier:q,generator:actual,vars:mapped,triggers:triggers,body:body,
        contained:contained,sequence:&ScopedSourceTriggerLocalVarSeqLaw{ops:contained.ops},
    }
    p.self=p
    return p,true
}

// Later selected generator caller must consume only the exact prefix.
// This check does not replay the map, hash variables, or invoke any
// generator/custom-filter operation. Native field projections remain
// tied to the retained original occurrence.
func(p *scopedSourceQuantifierTriggerPrefix) bound()bool{
    if p==nil||p.self!=p||p.generator==nil||p.generator!=DefaultTriggerGeneration||
        p.generator.Self()!=p.generator||p.contained==nil||p.sequence==nil||
        p.contained.ops==nil||p.sequence.ops!=p.contained.ops{return false}
    declarations,triggers,known:=ScopedSourceReadQuantifierVectors(p.quantifier)
    if !known||!declarations.same(p.vars.original)||!triggers.same(p.triggers)||
        len(p.vars.values)!=len(declarations.values)||!p.vars.known()||p.vars.lowerMarked!=declarations.lowerMarked{return false}
    if p.vars.lowerMarked{
        same,known:=sourcewritervec.Same(p.vars.lower,declarations.lower)
        if !known||same!=(len(p.vars.values)==0)||!sourcewritervec.SameCanonical(p.vars.lower,declarations.lower){return false}
    }else if len(p.vars.values)!=0&&p.vars.id==declarations.id{return false}
    if len(p.vars.original.values)!=len(declarations.values){return false}
    for i,d:=range declarations.values{if d!=p.vars.original.values[i]{return false}}
    for _,v:=range p.vars.values{if v==nil||v.Self()!=v{return false}}
    current:=p.quantifier.Exp()
    return sourceTriggerPrefixBodyOwner(p.body)&&sourceTriggerPrefixBodyOwner(current)&&current==p.body
}

// Occurrence admission only, not expression traversal or equality.
// Reject malformed/non-pointer native plugin projections before identity.
func sourceTriggerPrefixBodyOwner(body Exp)bool{
    if body==nil{return false}
    v:=reflect.ValueOf(body)
    if v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    owner,ok:=body.(interface{Self()any})
    return ok&&owner.Self()==body
}

// Exact original retained inputs and per-argument foreach capability.
// Merely acquiring these values does not call the original generator.
// A subsequent actual caller must supply the remaining source
// membership/equality/traversal dependencies before any dispatch.
func(p *scopedSourceQuantifierTriggerPrefix) inputs()(*DefaultTriggerGenerationT,scopedSourceTriggerMappedVars,Exp,
    func(Exp,func(*LocalVar)),*ScopedSourceTriggerLocalVarSeqLaw,bool){
    if !p.bound(){return nil,scopedSourceTriggerMappedVars{},nil,nil,nil,false}
    // Retain the actual mapped Vector occurrence in the returned capability.
    return p.generator,p.vars,p.body,p.contained.foreachContained,p.sequence,true
}

func(v scopedSourceTriggerMappedVars)known()bool{
    if len(v.values)>32{return false}
    if v.lowerMarked{
        if v.id!=nil||!v.lower.Known()||v.lower.Len()!=len(v.values){return false}
        for i,x:=range v.values{if v.lower.At(i)!=x{return false}}
    }else if v.id==nil||(len(v.values)==0)!=(v.id==scopedSourceOutlineVector0){return false}
    for _,x:=range v.values{if x==nil||x.Self()!=x{return false}}
    return true
}
func scopedSourceMapQuantifierLocalVars(declarations ScopedSourceQuantifierDeclVector)(scopedSourceTriggerMappedVars,bool){
    var no scopedSourceTriggerMappedVars
    if !declarations.matches(declarations.values){return no,false}
    if declarations.lowerMarked{
        // Actual lower immutable Vector.map; qualify all returned
        // LocalVars only after complete original callback evaluation.
        lower,known:=sourcewritervec.Map(declarations.lower,func(d *LocalVarDecl)(*LocalVar,bool){return d.LocalVar(),true})
        if !known{return no,false}
        mapped:=scopedSourceTriggerMappedVars{original:declarations,values:lower.Values(),lower:lower,lowerMarked:true}
        return mapped,mapped.known()
    }
    values:=make([]*LocalVar,len(declarations.values))
    for i,d:=range declarations.values{values[i]=d.LocalVar()}
    mapped:=scopedSourceTriggerMappedVars{original:declarations,id:scopedSourceOutlineMappedId(len(values)),values:values}
    return mapped,mapped.known()
}
