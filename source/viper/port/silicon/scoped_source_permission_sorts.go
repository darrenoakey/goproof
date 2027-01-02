// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala PSF and zero-primary permission sort constructors.
package silicon
type sourceAdditionalSortEffects struct{self *sourceAdditionalSortEffects;ids *sourceIdentifierModuleWitness;companion func(string)bool}
func(w *sourceAdditionalSortEffects)known()bool{return w!=nil&&w.self==w&&w.ids.known()&&w.companion!=nil}
func sourceNewPredicateSnapFunctionSort(codomain Sort,name string,w *sourceAdditionalSortEffects)(Sort,bool){
 if !sourceSortKnown(codomain)||!w.known()||!w.companion("PredicateSnapFunction"){return nil,false}
 x:=&PredicateSnapFunction{codomainSort:codomain,predName:name}
 // Original eager Identifier module before interpolated name and apply.
 module,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(module,"PSF["+name+"]",w.ids);if !k{return nil,false}
 return sourceAttachCompositeSort(x,&x.sortBase,"PredicateSnapFunction",id,codomain,nil,name)
}
func sourceNewPermissionFunctionSort(kind string,w *sourceAdditionalSortEffects)(Sort,bool){
 if !w.known(){return nil,false}
 var sort Sort;var base *sortBase;var name string
 switch kind{case "FieldPermFunction":if !w.companion(kind){return nil,false};x:=&FieldPermFunction{};sort,base,name=x,&x.sortBase,"FPM";case "PredicatePermFunction":if !w.companion(kind){return nil,false};x:=&PredicatePermFunction{};sort,base,name=x,&x.sortBase,"PPM";default:return nil,false}
 module,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(module,name,w.ids);if !k{return nil,false}
 return sourceAttachCompositeSort(sort,base,kind,id,nil,nil,"")
}
