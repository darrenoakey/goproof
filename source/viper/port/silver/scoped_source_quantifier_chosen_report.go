// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Message.scala321–327, selected retained trigger families.
package silver
type sourceChosenTriggerSeq struct{general SourceDomainSeq[*Trigger];legacy *scopedSourceTriggerList[*Trigger];legacyMarked bool}
func sourceChosenTriggerFields(q QuantifiedExp)(sourceChosenTriggerSeq,bool){
 if ScopedSourceLibraryQuantifierMarked(q){o,k:=sourceLibraryQuantifierFields(q);if !k{return sourceChosenTriggerSeq{},false};return sourceChosenTriggerSeq{general:o.triggers},true}
 f,k:=scopedSourceLowerQuantifierFields(q);if !k{return sourceChosenTriggerSeq{},false}
 if f.listMarked{return sourceChosenTriggerSeq{legacy:f.triggers,legacyMarked:true},true}
 return sourceChosenTriggerSeq{general:SourceDomainSeq[*Trigger]{vector:f.vector.lower}},true
}
func(s sourceChosenTriggerSeq)values()[]*Trigger{
 if s.legacyMarked{return sourceTriggerListValues(s.legacy)}
 return s.general.values()
}
func(s sourceChosenTriggerSeq)matches(native []*Trigger)bool{
 if s.legacyMarked{
  i:=0;for cell:=s.legacy;cell!=nil;cell=cell.tail{if i>=len(native)||native[i]!=cell.head{return false};i++};return i==len(native)
 }
 return s.general.known()&&s.general.matches(native)
}
type sourceChosenTriggersOwner struct{self *QuantifierChosenTriggersMessage;quantifier QuantifiedExp;triggers,oldTriggers sourceChosenTriggerSeq;quantType string}
func sourceChosenTriggersKnown(m *QuantifierChosenTriggersMessage)bool{
 if m==nil||m.sourceChosen==nil{return false};o:=m.sourceChosen
 if o.self!=m||o.quantifier!=m.quantifier||o.quantType!=m.quantType||!o.triggers.matches(m.triggers)||!o.oldTriggers.matches(m.oldTriggers){return false}
 switch o.quantifier.(type){case *Forall:return o.quantType=="Forall";case *Exists:return o.quantType=="Exists"}
 return false
}
func ScopedSourceSiliconChosenTriggersMessage(result,original QuantifiedExp,simpleName func(QuantifiedExp)(string,bool))(*QuantifierChosenTriggersMessage,bool){
 if simpleName==nil{return nil,false}
 // Original res.triggers then independent original.triggers, actual
 // retained receiver families, no new collection reconstruction.
 triggers,k:=sourceChosenTriggerFields(result);if !k{return nil,false}
 old,k:=sourceChosenTriggerFields(original);if !k{return nil,false}
 m:=&QuantifierChosenTriggersMessage{quantifier:result,triggers:triggers.values(),oldTriggers:old.values()}
 // Original eager quant_type = quantifier.getClass.getSimpleName.
 // Actual class metadata callback required; only selected concrete names.
 name,k:=simpleName(result);if !k{return nil,false};m.quantType=name
 m.sourceChosen=&sourceChosenTriggersOwner{m,result,triggers,old,name}
 return m,sourceChosenTriggersKnown(m)
}
