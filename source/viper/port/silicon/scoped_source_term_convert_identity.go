// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala350,2883–2890 original Term.convert selected no-op
// SortWrapper.apply same actual sort. Fresh pair, no pool lookup.
package silicon
import "gobra-direct/viper/rt"
type sourceSortWrapperArgs struct{term Term;to Sort}
func(o *SortWrapperObjT)requireOrdinarySortWrapperModule(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeWrapper=true}
func(o *SortWrapperObjT)Unapply(x *SortWrapper)rt.Option[rt.Tuple2[Term,Sort]]{
 o.requireOrdinarySortWrapperModule();return o.condFlyweightFactoryBase.Unapply(x)
}
func sourceTermConvertIdentity(t Term,to Sort,w *sourceSelectedFactoryWitness)(Term,bool){
 if !sourceSelectedTermKnown(t)||!sourceSortKnown(to)||!sourceSelectedFactoryModule(SortWrapperObj,w){return nil,false}
 // Original binary companion apply creates fresh actual Tuple2,
 // first guard evaluates term.sort before existing to.
 pair:=&sourceSortWrapperArgs{term:t,to:to}
 same,k:=sourceSortEqual(pair.term.Sort(),pair.to);if !k||!same{return nil,false}
 return pair.term,true
}
