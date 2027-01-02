// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Expression.scala27,42 and Expressions.scala419–422 actual
// whenInhaling and topLevelConjuncts retained source immutable List.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceProducerWhenInhaling(e Exp)(Exp,bool){return sourcePermissionView(e,true)}
func ScopedSourceConsumerWhenExhaling(e Exp)(Exp,bool){return sourcePermissionView(e,false)}
func sourceProducerConjuncts(e Exp)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !sourcePermissionNodeProductAdmitted(e){return no,false}
 if a,k:=e.(*And);k{
  // Original independent extracted operands before recursive calls,
  // strict left concat right; no nested child's lazy getter.
  l,r:=a.Left(),a.Right()
  left,k:=sourceProducerConjuncts(l);if !k{return no,false}
  right,k:=sourceProducerConjuncts(r);if !k{return no,false}
  return sourcewriterlist.Concat(left,right),true
 }
 return sourcewriterlist.Literal(e),true
}
func(b *expBase)sourceProducerTopLevelConjuncts()(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp];e,k:=b.Self().(Exp);if !k||!sourcePermissionNodeProductAdmitted(e){return no,false}
 // Same original expBase Lazy, native prior initialization cannot
 // certify source ownership; logical native slice only technical projection.
 _,k=b.topLevelConjs.GetQualified(func()([]Exp,bool){
  r,k:=sourceProducerConjuncts(e);if !k{return nil,false};b.sourceTopLevelConjs=r
  return r.Values(),true
 },func(v []Exp)bool{return b.sourceTopLevelConjs.Known()&&sourceProgramListMatches(b.sourceTopLevelConjs,v)})
 if !k{return no,false};return b.sourceTopLevelConjs,true
}
func ScopedSourceProducerTopLevelConjuncts(e Exp)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp];if !sourcePermissionNodeProductAdmitted(e){return no,false}
 x,k:=e.(interface{sourceProducerTopLevelConjuncts()(sourcewriterlist.List[Exp],bool)});if !k{return no,false};return x.sourceProducerTopLevelConjuncts()
}
