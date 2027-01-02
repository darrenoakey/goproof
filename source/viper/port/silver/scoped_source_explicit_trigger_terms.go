// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Gobra AssertionEncoding.scala232–235 explicit Trigger source
// constructor and Silver Nodes.scala29 first-list source Vector.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

type scopedSourceExplicitTriggerTerms struct{
    owner *Trigger
    terms sourcewritervec.SourceWriterEffectVector[Exp]
}
func ScopedSourceNewExplicitTrigger(terms sourcewritervec.SourceWriterEffectVector[Exp],pos Position,info Info,errT ErrorTrafo)(*Trigger,bool){
    if !terms.Known(){return nil,false}
    for i:=0;i<terms.Len();i++{if !scopedSourceGoCallFixedOwned(terms.At(i)){return nil,false}}
    t:=NewTrigger(terms.Values(),pos,info,errT)
    t.sourceExplicitTerms=&scopedSourceExplicitTriggerTerms{t,terms}
    return t,true
}
func ScopedSourceExplicitTriggerMarked(t *Trigger)bool{return t!=nil&&t.sourceExplicitTerms!=nil}
func ScopedSourceExplicitTriggerTerms(t *Trigger)(sourcewritervec.SourceWriterEffectVector[Exp],bool){
    var no sourcewritervec.SourceWriterEffectVector[Exp]
    if t==nil||t.Self()!=t||t.sourceGeneratedTerms!=nil||t.sourceLibraryTerms!=nil||t.sourceExplicitTerms==nil{return no,false}
    owner:=t.sourceExplicitTerms
    if owner.owner!=t||!owner.terms.Known()||owner.terms.Len()!=len(t.exps){return no,false}
    for i,e:=range t.exps{if !scopedSourceGoCallFixedOwned(e)||e!=owner.terms.At(i){return no,false}}
    return owner.terms,true
}
func ScopedSourceExplicitTriggerSubnodes(t *Trigger)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    terms,known:=ScopedSourceExplicitTriggerTerms(t)
    if !known{return sourcewritervec.SourceWriterEffectVector[Node]{},false}
    return sourcewritervec.CovariantView[Exp,Node](terms)
}
