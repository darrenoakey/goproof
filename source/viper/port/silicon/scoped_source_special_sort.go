// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala MagicWandSnapFunction and three heap case objects.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/deps/scalavalue")
type sourceSpecialSortModuleWitness struct{self *sourceSpecialSortModuleWitness;ids *sourceIdentifierModuleWitness;access func(string,Sort)(firstInitialization,known bool)}
func(w *sourceSpecialSortModuleWitness)known()bool{return w!=nil&&w.self==w&&w.ids.known()&&w.access!=nil}
type sourceSpecialSortOwner struct{self Sort;base *sortBase;witness *sourceSpecialSortModuleWitness;kind,name string;eager Identifier;stringLazy rt.Lazy[string];stringKnown bool}
func sourceSpecialSortSelect(kind string)(Sort,*sortBase,string,bool){switch kind{case "MagicWandSnapFunction":return MagicWandSnapFunction,&MagicWandSnapFunction.sortBase,"MWSF",true;case "WandHeapSort":return WandHeapSort,&WandHeapSort.sortBase,"Hp[MWSF]",true;case "PredHeapSort":return PredHeapSort,&PredHeapSort.sortBase,"Hp[Pred]",true;case "PredMaskSort":return PredMaskSort,&PredMaskSort.sortBase,"Hp[PredMask]",true};return nil,nil,"",false}
func sourceSpecialSortFields(s Sort)(*sourceSpecialSortOwner,bool){
 var kind string;switch s{case MagicWandSnapFunction:kind="MagicWandSnapFunction";case WandHeapSort:kind="WandHeapSort";case PredHeapSort:kind="PredHeapSort";case PredMaskSort:kind="PredMaskSort";default:return nil,false}
 actual,b,name,k:=sourceSpecialSortSelect(kind);if !k||actual!=s||b.sourceSpecial==nil||b.sourceAtomic!=nil||b.sourceComposite!=nil{return nil,false};o:=b.sourceSpecial
 if o.self!=s||o.base!=b||o.kind!=kind||o.name!=name||!o.witness.known(){return nil,false}
 if kind=="MagicWandSnapFunction"{id,k:=o.eager.(*SimpleIdentifier);return o,k&&sourceSimpleIdentifierKnown(id)&&id==b.id&&id.sourceSimple.name==name}
 return o,o.eager==nil
}
func sourceSpecialSortKnown(s Sort)bool{_,k:=sourceSpecialSortFields(s);return k}
func sourceSpecialSort(kind string,w *sourceSpecialSortModuleWitness)(Sort,bool){
 if !w.known(){return nil,false};sort,b,name,k:=sourceSpecialSortSelect(kind);if !k{return nil,false}
 first,k:=w.access(kind,sort);if !k{return nil,false}
 if first{
  if b.sourceSpecial!=nil||b.sourceAtomic!=nil||b.sourceComposite!=nil{return nil,false}
  o:=&sourceSpecialSortOwner{self:sort,base:b,witness:w,kind:kind,name:name}
  // Only MagicWandSnapFunction has original eager val id. The other
  // three define id as a method; no source Identifier created at init.
  if kind=="MagicWandSnapFunction"{module,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(module,name,w.ids);if !k{return nil,false};o.eager=id;b.id=id}
  b.sourceSpecial=o
 }
 o,k:=sourceSpecialSortFields(sort);return sort,k&&o.witness==w
}
func sourceSpecialSortId(s Sort)(Identifier,bool){
 o,k:=sourceSpecialSortFields(s);if !k{return nil,false};if o.eager!=nil{return o.eager,true}
 // Original def id constructs a new actual Identifier on EACH demand.
 module,k:=sourceIdentifierModule(o.witness.ids);if !k{return nil,false};return sourceIdentifierApply(module,o.name,o.witness.ids)
}
func sourceSpecialSortString(s Sort)(string,bool){
 o,k:=sourceSpecialSortFields(s);if !k{return "",false}
 return o.stringLazy.GetQualified(func()(string,bool){id,k:=sourceSpecialSortId(s);if !k{return "",false};a,k:=id.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(a){return "",false};o.stringKnown=true;return a.sourceSimple.toString,true},func(string)bool{return o.stringKnown})
}
func sourceSpecialSortHash(s Sort)(uint32,bool){o,k:=sourceSpecialSortFields(s);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.kind)}
