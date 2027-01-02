// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra AssertionEncoding.scala41–59,114–123,238–244 and
// ViperWriter.scala228–231; internal Program.scala628–636.
// Silver Expression.scala Forall/Exists source first-list constructor.
// Actual selected Vector0/Vector1 declaration map and trigger sequence
// results; no arbitrary Seq input or automatic trigger certification.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

// Actual typed source occurrences use the same previously reviewed
// Vector0 canonical witness and fresh nonempty Vector1 occurrence.
type ScopedSourceQuantifierDeclVector struct{
    id *scopedSourceOutlineVectorId
    values []*LocalVarDecl
    lower sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    lowerMarked bool
}
type ScopedSourceQuantifierTriggerVector struct{
    id *scopedSourceOutlineVectorId
    values []*Trigger
    lower sourcewritervec.SourceWriterEffectVector[*Trigger]
    lowerMarked bool
}

// Actual vars map ctx.variable result. No declaration LocalVar lazy
// demand (the later Expressions.generateTriggerGroups owns that).
func ScopedSourceMappedQuantifierDecls(values []*LocalVarDecl)ScopedSourceQuantifierDeclVector{
    if len(values)>32{return ScopedSourceQuantifierDeclVector{}}
    for _,d:=range values{if d==nil||d.Self()!=d{return ScopedSourceQuantifierDeclVector{}}}
    return ScopedSourceQuantifierDeclVector{id:scopedSourceOutlineMappedId(len(values)),values:append([]*LocalVarDecl(nil),values...)}
}

// Actual Writer.sequence result Vector of translated source Triggers,
// not a claim about each Trigger's own internal expression collection.
func ScopedSourceSequencedQuantifierTriggers(values []*Trigger)ScopedSourceQuantifierTriggerVector{
    if len(values)>32{return ScopedSourceQuantifierTriggerVector{}}
    for _,tr:=range values{if tr==nil||tr.Self()!=tr{return ScopedSourceQuantifierTriggerVector{}}}
    return ScopedSourceQuantifierTriggerVector{id:scopedSourceOutlineMappedId(len(values)),values:append([]*Trigger(nil),values...)}
}
func(v ScopedSourceQuantifierDeclVector) matches(values []*LocalVarDecl)bool{
    if len(v.values)!=len(values)||len(values)>32{return false}
    if v.lowerMarked{
        if v.id!=nil||!v.lower.Known()||v.lower.Len()!=len(v.values){return false}
        for i,x:=range v.values{if v.lower.At(i)!=x{return false}}
    }else if v.id==nil||(len(values)==0)!=(v.id==scopedSourceOutlineVector0){return false}
    for i,d:=range v.values{if d==nil||d.Self()!=d||values[i]!=d{return false}}
    return true
}
func(v ScopedSourceQuantifierTriggerVector) matches(values []*Trigger)bool{
    if len(v.values)!=len(values)||len(values)>32{return false}
    if v.lowerMarked{
        if v.id!=nil||!v.lower.Known()||v.lower.Len()!=len(v.values){return false}
        for i,x:=range v.values{if v.lower.At(i)!=x{return false}}
    }else if v.id==nil||(len(values)==0)!=(v.id==scopedSourceOutlineVector0){return false}
    for i,tr:=range v.values{if tr==nil||tr.Self()!=tr||values[i]!=tr{return false}}
    return true
}

type scopedSourceQuantifierVectors struct{
    owner QuantifiedExp
    variables ScopedSourceQuantifierDeclVector
    triggers ScopedSourceQuantifierTriggerVector
    scope sourcewritervec.SourceWriterEffectVector[Declaration]
    // Access only while the original quantifier autoTrigger Lazy is locked.
    sourceAutoKnown bool
    // An unavailable selected initializer can have consumed the shared
    // source singleton counter. Do not retry that technical failure.
    sourceAutoAttempted bool
}

// Original constructor always occurs exactly once. Bind the two actual
// source vector occurrences only when their concrete projections still
// agree. No automatic-trigger lazy demand, no alternate constructor.
func ScopedSourceNewQuantifierForall(variables []*LocalVarDecl,triggers []*Trigger,exp Exp,pos Position,info Info,errT ErrorTrafo,
    v ScopedSourceQuantifierDeclVector,t ScopedSourceQuantifierTriggerVector)*Forall{
    q:=NewForall(variables,triggers,exp,pos,info,errT)
    if v.matches(variables)&&t.matches(triggers)&&v.lowerMarked==t.lowerMarked&&(!v.lowerMarked||sourcewritervec.SameCanonical(v.lower,t.lower)){
        scope,known:=sourceQuantifiedScope(v,q)
        if known{q.sourceQuantifierVectors=&scopedSourceQuantifierVectors{owner:q,variables:v,triggers:t,scope:scope}}
    }
    return q
}
func ScopedSourceNewQuantifierExists(variables []*LocalVarDecl,triggers []*Trigger,exp Exp,pos Position,info Info,errT ErrorTrafo,
    v ScopedSourceQuantifierDeclVector,t ScopedSourceQuantifierTriggerVector)*Exists{
    q:=NewExists(variables,triggers,exp,pos,info,errT)
    if v.matches(variables)&&t.matches(triggers)&&v.lowerMarked==t.lowerMarked&&(!v.lowerMarked||sourcewritervec.SameCanonical(v.lower,t.lower)){
        scope,known:=sourceQuantifiedScope(v,q)
        if known{q.sourceQuantifierVectors=&scopedSourceQuantifierVectors{owner:q,variables:v,triggers:t,scope:scope}}
    }
    return q
}

// Actual original quantifier owner, not arbitrary native Forall/Exists.
// Later source collection consumers may read retained occurrence values
// only after this exact binding; ordinary rewritten/new quantifiers
// deliberately do not get inherited source witnesses.
func ScopedSourceReadQuantifierVectors(q QuantifiedExp)(ScopedSourceQuantifierDeclVector,ScopedSourceQuantifierTriggerVector,bool){
    var w *scopedSourceQuantifierVectors
    switch x:=q.(type){
    case *Forall:
        if x==nil||x.Self()!=x||x.sourceAutoGenerated!=nil||x.sourceRewrittenList!=nil||x.sourceLibraryQuantifier!=nil{return ScopedSourceQuantifierDeclVector{},ScopedSourceQuantifierTriggerVector{},false}
        w=x.sourceQuantifierVectors
    case *Exists:
        if x==nil||x.Self()!=x||x.sourceAutoGenerated!=nil||x.sourceRewrittenList!=nil||x.sourceLibraryQuantifier!=nil{return ScopedSourceQuantifierDeclVector{},ScopedSourceQuantifierTriggerVector{},false}
        w=x.sourceQuantifierVectors
    default:return ScopedSourceQuantifierDeclVector{},ScopedSourceQuantifierTriggerVector{},false
    }
    if w==nil||w.owner!=q||!w.variables.matches(q.Variables())||!w.triggers.matches(q.Triggers())||w.variables.lowerMarked!=w.triggers.lowerMarked||(w.variables.lowerMarked&&!sourcewritervec.SameCanonical(w.variables.lower,w.triggers.lower)){
        return ScopedSourceQuantifierDeclVector{},ScopedSourceQuantifierTriggerVector{},false
    }
    if w.variables.lowerMarked&&!sourceQuantifiedScopeBound(w.variables,w.scope,q){return ScopedSourceQuantifierDeclVector{},ScopedSourceQuantifierTriggerVector{},false}
    return w.variables,w.triggers,true
}

// Actual source lower Writer result/view retains the same occurrence;
// separate legacy site IDs remain unchanged and are never fabricated.
func ScopedSourceQuantifierDeclFromLower(v sourcewritervec.SourceWriterEffectVector[*LocalVarDecl])(ScopedSourceQuantifierDeclVector,bool){
    var no ScopedSourceQuantifierDeclVector
    if !v.Known()||v.Len()>32{return no,false}
    result:=ScopedSourceQuantifierDeclVector{lower:v,lowerMarked:true,values:v.Values()}
    return result,result.matches(result.values)
}
func(v ScopedSourceQuantifierDeclVector) same(other ScopedSourceQuantifierDeclVector)bool{
    if !v.matches(v.values)||!other.matches(other.values)||v.lowerMarked!=other.lowerMarked{return false}
    if v.lowerMarked{
        same,known:=sourcewritervec.Same(v.lower,other.lower)
        return known&&same
    }
    return v.id==other.id
}

// Actual source lower Writer result/view retains the same occurrence;
// separate legacy site IDs remain unchanged and are never fabricated.
func ScopedSourceQuantifierTriggerFromLower(v sourcewritervec.SourceWriterEffectVector[*Trigger])(ScopedSourceQuantifierTriggerVector,bool){
    var no ScopedSourceQuantifierTriggerVector
    if !v.Known()||v.Len()>32{return no,false}
    result:=ScopedSourceQuantifierTriggerVector{lower:v,lowerMarked:true,values:v.Values()}
    return result,result.matches(result.values)
}
func(v ScopedSourceQuantifierTriggerVector) same(other ScopedSourceQuantifierTriggerVector)bool{
    if !v.matches(v.values)||!other.matches(other.values)||v.lowerMarked!=other.lowerMarked{return false}
    if v.lowerMarked{
        same,known:=sourcewritervec.Same(v.lower,other.lower)
        return known&&same
    }
    return v.id==other.id
}
