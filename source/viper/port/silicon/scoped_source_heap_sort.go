// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala HeapSort case class and MaskSort parent construction.
package silicon
import "gobra-direct/viper/silver"
type sourceHeapSortEffects struct{self *sourceHeapSortEffects;ids *sourceIdentifierModuleWitness;atomic *sourceAtomicSortModuleWitness;companion func()bool;maskAccess func(*MaskSortT)(firstInitialization,known bool)}
func(w *sourceHeapSortEffects)known()bool{return w!=nil&&w.self==w&&w.ids.known()&&w.atomic!=nil&&w.atomic.self==w.atomic&&w.atomic.access!=nil&&w.companion!=nil&&w.maskAccess!=nil}
func sourceHeapSortInit(v HeapSort,b *HeapSortBase,value Sort,w *sourceHeapSortEffects)(Sort,bool){
 if !w.known()||!sourceSortKnown(value){return nil,false};b.valueSort=value
 // Actual original eager Identifier receiver then interpolation of valueSort.
 module,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};valueText,k:=sourceSortString(value);if !k{return nil,false};id,k:=sourceIdentifierApply(module,"Hp["+valueText+"]",w.ids);if !k{return nil,false}
 return sourceAttachCompositeSort(v,&b.sortBase,"HeapSort",id,value,nil,"")
}
func sourceNewHeapSort(value Sort,w *sourceHeapSortEffects)(Sort,bool){
 if !w.known()||!sourceSortKnown(value)||!w.companion(){return nil,false};x:=&HeapSortImpl{};return sourceHeapSortInit(x,&x.HeapSortBase,value,w)
}
func sourceMaskSort(w *sourceHeapSortEffects)(Sort,bool){
 if !w.known(){return nil,false};x:=MaskSort;first,k:=w.maskAccess(x);if !k{return nil,false}
 if first{
  if x.sourceComposite!=nil{return nil,false}
  // Original object extends HeapSort(Perm): actual stable Perm module
  // before direct parent constructor; no HeapSort.apply companion demand.
  perm,k:=sourceAtomicSort("Perm",w.atomic);if !k{return nil,false};_,k=sourceHeapSortInit(x,&x.HeapSortBase,perm,w);if !k{return nil,false};x.sourceMaskWitness=w
 }
 return x,sourceCompositeSortKnown(x)&&x.valueSort==Perm&&x.sourceMaskWitness==w
}
func sourceHeapSortBaseKnown(b *HeapSortBase)bool{return b!=nil&&b.sourceComposite!=nil&&b.sourceComposite.base==&b.sortBase&&sourceCompositeSortKnown(b.sourceComposite.self)}
func sourceHeapSortBaseEqual(b *HeapSortBase,other any)(bool,bool){
 if !sourceHeapSortBaseKnown(b){return false,false};o,k:=other.(Sort);if !k||!sourceSortKnown(o){return false,false};return sourceSortEqual(b.sourceComposite.self,o)
}
func(b *HeapSortBase)requireOrdinaryHeapSort(){if b.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort native product held"})}}
