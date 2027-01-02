// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultSnapshotSupporter concrete constructor and actual
// selected source sort callbacks.
package silicon
import "gobra-direct/viper/silver"
func(x *DefaultSnapshotSupporter)requireOrdinarySnapshotSupporter(){
 if x.sourceSnapshot!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SnapshotSupporter native entry held"})}
}
func sourceNewDefaultSnapshotSupporter(c *DefaultSymbolConverterImpl,factory *sourceSymbolSortFactory,modules *sourceAtomicSortModuleWitness)(*DefaultSnapshotSupporter,bool){
 if !factory.known(c)||modules==nil||factory.modules!=modules||modules.self!=modules||modules.access==nil{return nil,false}
 // Original fresh concrete supporter primary symbolConverter only.
 x:=&DefaultSnapshotSupporter{symbolConverter:c};x.InitSelf(x)
 w:=&sourceSnapshotSortWitness{supporter:x,converter:c,factory:factory,
  snapSort:func()(Sort,bool){return sourceAtomicSort("Snap",modules)},
  toSort:func(actual SymbolConverter,typ silver.Type)(Sort,bool){if actual!=c{return nil,false};return sourceSymbolConverterToSort(c,typ,factory)},
  sortEqual:sourceSortEqual,
  fieldValueFunction:sourceNewFieldValueFunctionSort,
 };w.self=w;x.sourceSnapshot=w
 return x,w.known(x)
}
