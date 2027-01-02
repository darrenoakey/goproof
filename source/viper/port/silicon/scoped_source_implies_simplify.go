// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Terms.scala1064–1076 Implies.apply selected stable Boolean
// simplifications, before recursive/non-simplifying factory branches.
package silicon
import "gobra-direct/viper/rt"
func(o *ImpliesObjT)requireOrdinaryImpliesFactory(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeImplies=true}
func(o *ImpliesObjT)Unapply(v *Implies)rt.Option[rt.Tuple2[Term,Term]]{o.requireOrdinaryImpliesFactory();return o.condFlyweightFactoryBase.Unapply(v)}
func sourceImpliesModule(w *sourceSelectedFactoryWitness)(*ImpliesObjT,bool){
 if ImpliesObj.sourceNativeImplies||!sourceSelectedFactoryModule(ImpliesObj,w){return nil,false};return ImpliesObj,true
}
type sourceImpliesPair struct{left,right Term}
func sourceImpliesSelected(module *ImpliesObjT,left,right Term,w *sourceTermKeyEffects,bools *sourceBooleanLiteralWitness)(Term,bool){
 if !w.known()||!bools.known()||!sourceSelectedFactoryKnown(module,w.factories)||!sourceBuiltinAxiomTermKeyKnown(left)||!sourceBuiltinAxiomTermKeyKnown(right){return nil,false}
 // Actual tuple argument before original ordered stable patterns.
 pair:=&sourceImpliesPair{left:left,right:right}
 t,k:=sourceBooleanLiteralAccess(true,bools);if !k{return nil,false}
 same,k:=sourceBuiltinAxiomTermEqual(t,pair.left,w);if !k{return nil,false};if same{return pair.right,true}
 f,k:=sourceBooleanLiteralAccess(false,bools);if !k{return nil,false}
 same,k=sourceBuiltinAxiomTermEqual(f,pair.left,w);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,bools)}
 t,k=sourceBooleanLiteralAccess(true,bools);if !k{return nil,false}
 same,k=sourceBuiltinAxiomTermEqual(t,pair.right,w);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,bools)}
 // Nested Implies extractor, generic equality and create held.
 return nil,false
}
