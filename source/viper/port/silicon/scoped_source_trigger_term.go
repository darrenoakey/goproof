// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("strings";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt";"gobra-direct/viper/silver")
type sourceTriggerWitness struct{self *sourceTriggerWitness;module func(*TriggerObjT)bool;class func()bool}
type sourceTriggerOwner struct{
    self *Trigger
    p sourcewriterlist.List[Term]
    witness *sourceTriggerWitness
    stringLazy rt.Lazy[string]
    stringKnown bool
}
func sourceTriggerModule(w *sourceTriggerWitness)bool{return w!=nil&&w.self==w&&w.module!=nil&&w.module(TriggerObj)}
func sourceActualTrigger(p sourcewriterlist.List[Term],w *sourceTriggerWitness)(*Trigger,bool){
    if w==nil||w.self!=w||!p.Known()||!sourcewriterlist.Forall(p,sourceSelectedTermKnown)||w.class==nil||!w.class(){return nil,false}
    x:=&Trigger{p:p.Values()};x.sourceTrigger=&sourceTriggerOwner{self:x,p:p,witness:w}
    return x,sourceTriggerKnown(x)
}
func sourceTriggerApplyTerm(t Term,w *sourceTriggerWitness)(*Trigger,bool){
    // Original apply(t) actual fresh t :: Nil then concrete constructor.
    if !sourceSelectedTermKnown(t){return nil,false};return sourceActualTrigger(sourcewriterlist.Cons(t,sourcewriterlist.Nil[Term]()),w)
}
func sourceTriggerKnown(x *Trigger)bool{
    if x==nil||x.sourceTrigger==nil{return false};o:=x.sourceTrigger
    if o.self!=x||o.witness==nil||o.witness.self!=o.witness||!o.p.Known()||o.p.Len()!=len(x.p){return false}
    i:=0;return sourcewriterlist.Forall(o.p,func(t Term)bool{same:=sourceSelectedTermKnown(t)&&t==x.p[i];i++;return same})
}
func sourceTriggerString(x *Trigger)(string,bool){
    if !sourceTriggerKnown(x){return "",false};o:=x.sourceTrigger
    return o.stringLazy.GetQualified(func()(string,bool){
        // Original p.mkString(",") completes before outer interpolation.
        inner,k:=sourceTriggerMkString(o.p);if !k{return "",false}
        o.stringKnown=true;return "{"+inner+"}",true
    },func(string)bool{return o.stringKnown})
}
type sourceTriggerIterator struct{rest sourcewriterlist.List[Term]}
func(i *sourceTriggerIterator)hasNext()bool{return !i.rest.IsEmpty()}
func(i *sourceTriggerIterator)next()(Term,bool){if i.rest.IsEmpty(){return nil,false};v:=i.rest.Head();i.rest=i.rest.DropOne();return v,true}
func sourceTriggerMkString(p sourcewriterlist.List[Term])(string,bool){
    if !p.Known(){return "",false}
    if p.IsEmpty(){return "",true}
    var b strings.Builder
    i:=&sourceTriggerIterator{rest:p}
    if i.hasNext(){
        t,k:=i.next();if !k{return "",false};s,k:=sourceSelectedTermString(t);if !k{return "",false};b.WriteString(s)
        for i.hasNext(){b.WriteString(",");t,k=i.next();if !k{return "",false};s,k=sourceSelectedTermString(t);if !k{return "",false};b.WriteString(s)}
    }
    return b.String(),true
}
func(x *Trigger)requireOrdinaryTrigger(){if x.sourceTrigger!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Trigger native entry held"})}}
