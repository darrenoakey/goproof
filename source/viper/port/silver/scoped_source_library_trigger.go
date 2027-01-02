// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala727 actual explicit library Trigger(Seq(...)) List;
// separate source owner from generated candidate List and explicit Vec.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type scopedSourceLibraryTriggerTerms struct{
    owner *Trigger
    terms sourcewriterlist.List[Exp]
}
func ScopedSourceLibraryTriggerMarked(t *Trigger)bool{return t!=nil&&t.sourceLibraryTerms!=nil}
func ScopedSourceNewLibraryTrigger(terms sourcewriterlist.List[Exp],pos Position,info Info,errT ErrorTrafo)(*Trigger,bool){
    if !terms.Known()||!sourcewriterlist.Forall(terms,sourcePureFunctionNodeOwnedExp){return nil,false}
    t:=NewTrigger(terms.Values(),pos,info,errT)
    t.sourceLibraryTerms=&scopedSourceLibraryTriggerTerms{owner:t,terms:terms}
    _,known:=ScopedSourceLibraryTriggerTerms(t);return t,known
}
func sourcePureFunctionNodeOwnedExp(e Exp)bool{return sourcePureFunctionNodeOwned(e)}
func ScopedSourceLibraryTriggerTerms(t *Trigger)(sourcewriterlist.List[Exp],bool){
    var no sourcewriterlist.List[Exp]
    if !ScopedSourceLibraryTriggerMarked(t)||t.Self()!=t||t.sourceExplicitTerms!=nil||t.sourceGeneratedTerms!=nil{return no,false}
    o:=t.sourceLibraryTerms
    if o.owner!=t||!sourceProgramListMatches(o.terms,t.exps)||!sourcewriterlist.Forall(o.terms,sourcePureFunctionNodeOwnedExp){return no,false}
    return o.terms,true
}
func ScopedSourceLibraryTriggerNodes(t *Trigger)(sourcewriterlist.List[Node],bool){
    terms,known:=ScopedSourceLibraryTriggerTerms(t)
    if !known{return sourcewriterlist.List[Node]{},false}
    return sourcewriterlist.CovariantView[Exp,Node](terms)
}
