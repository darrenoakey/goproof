// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual generated Trigger(set.exps)() first-list retained source List,
// Expression.scala Forall/Exists.autoTrigger and Nodes.scala Trigger.
package silver

type scopedSourceGeneratedTriggerTerms struct{
    owner *Trigger
    terms *scopedSourceTriggerList[Exp]
}
func sourceNewGeneratedTrigger(native []Exp,terms *scopedSourceTriggerList[Exp])*Trigger{
    t:=NewTrigger(native,NoPosition,NoInfo,NoTrafos)
    t.sourceGeneratedTerms=&scopedSourceGeneratedTriggerTerms{owner:t,terms:terms}
    return t
}
func sourceGeneratedTriggerMarked(t *Trigger)bool{return t!=nil&&t.sourceGeneratedTerms!=nil}
func sourceGeneratedTriggerTerms(t *Trigger)(*scopedSourceTriggerList[Exp],bool){
    if t==nil||t.Self()!=t||t.sourceGeneratedTerms==nil||t.sourceExplicitTerms!=nil||t.sourceLibraryTerms!=nil||t.sourceGeneratedTerms.owner!=t{return nil,false}
    owner:=t.sourceGeneratedTerms
    i:=0
    for term:=owner.terms;term!=nil;term=term.tail{
        if i>=len(t.exps)||term.head!=t.exps[i]{return nil,false}
        if _,known:=sourceTriggerExpressionKeyClass(term.head);!known{return nil,false}
        i++
    }
    return owner.terms,i==len(t.exps)
}
// Original Nodes.Trigger(exps) returns the retained source Seq by
// covariance; native projection only for the existing Nodes ABI.
func sourceGeneratedTriggerSubnodes(t *Trigger)([]Node,bool){
    terms,known:=sourceGeneratedTriggerTerms(t)
    if !known{return nil,false}
    var projection []Node
    for n:=terms;n!=nil;n=n.tail{projection=append(projection,n.head)}
    return projection,true
}
