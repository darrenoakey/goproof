// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ResourceDescriptions selected delayed property construction.
// Actual distinct concrete description methods, case primaries and Seq
// factories; no property interpretation or physical effects inferred.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcearrayseq")
type sourceDelayedPropertyWitness struct{
 self *sourceDelayedPropertyWitness
 resources *sourceResourcesWitness
 each *sourcePropertyForEachWitness
 contains func(string,string)(bool,bool)
 wrapOne func(*Property)bool
 wrapPair func(*Property,*Property)bool
 wrapEmpty func()bool
}
func(w *sourceDelayedPropertyWitness)known()bool{return w!=nil&&w.self==w&&w.resources.known()&&w.each.known()&&w.contains!=nil&&w.wrapOne!=nil&&w.wrapPair!=nil&&w.wrapEmpty!=nil}
type sourceDelayedPropertyOwner struct{self *Property;w *sourceDelayedPropertyWitness;name,description string;expr *ForEach}
func sourceDelayedPropertyNative(x *Property){if x!=nil&&x.sourceProperty!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Property native fields held"})}}
func sourceDelayedPropertyKnown(x *Property,w *sourceDelayedPropertyWitness)bool{
 if x==nil||!w.known()||x.sourceProperty==nil{return false};o:=x.sourceProperty
 return o.self==x&&o.w==w&&o.expr==x.expression&&sourcePropertyForEachKnown(o.expr,w.each)&&o.name==x.name&&o.description==x.description&&
 ((o.name=="valNeqImpliesLocNeq"&&o.description=="Different values imply different arguments")||(o.name=="permUpperBoundDiseq"&&o.description=="Permission sum greater than one implies non-equal receivers"))
}
func sourceNewDelayedProperty(w *sourceDelayedPropertyWitness,expr func()(*ForEach,bool),name,description string)(*Property,bool){
 if !w.known()||expr==nil||!w.each.operators.cases.module("Property"){return nil,false}
 e,k:=expr();if !k||!sourcePropertyForEachKnown(e,w.each)||!w.each.operators.cases.class("Property"){return nil,false}
 x:=&Property{expression:e,name:name,description:description}
 // Original require receiver before actual String.contains(" ") then
 // successful by-name message remains unforced.
 if !w.each.operators.cases.predef(){return nil,false}
 contains,k:=w.contains(x.name," ");if !k||contains{return nil,false}
 x.sourceProperty=&sourceDelayedPropertyOwner{self:x,w:w,name:name,description:description,expr:e}
 return x,sourceDelayedPropertyKnown(x,w)
}
func sourcePropertyHeldChunk(c *ChunkVariable)func()(ChunkPlaceholder,bool){return func()(ChunkPlaceholder,bool){return c,true}}
func sourcePropertyHeldPermission(p PropertyExpression[Permission])func()(PropertyExpression[Permission],bool){return func()(PropertyExpression[Permission],bool){return p,true}}
func sourcePropertyHeldBoolean(p PropertyExpression[Boolean])func()(PropertyExpression[Boolean],bool){return func()(PropertyExpression[Boolean],bool){return p,true}}
func sourcePropertyPermissionOf(w *sourcePropertyOperatorWitness,c *ChunkVariable)func()(PropertyExpression[Permission],bool){return func()(PropertyExpression[Permission],bool){return sourcePropertyPermissionAccess(w.cases,sourcePropertyHeldChunk(c))}}
func sourcePropertyValueOf(w *sourcePropertyOperatorWitness,c *ChunkVariable)func()(PropertyExpression[Value],bool){return func()(PropertyExpression[Value],bool){return sourcePropertyValueAccess(w.cases,sourcePropertyHeldChunk(c))}}
func sourcePropertyArgumentOf(w *sourcePropertyOperatorWitness,c *ChunkVariable)func()(PropertyExpression[Argument],bool){return func()(PropertyExpression[Argument],bool){return sourcePropertyArgumentAccess(w.cases,sourcePropertyHeldChunk(c))}}
func sourceDelayedPropertyArgumentNeq(w *sourcePropertyOperatorWitness,c1,c2 *ChunkVariable)(*PropertyNot,bool){
 return sourcePropertyNot(w,func()(PropertyExpression[Boolean],bool){return sourcePropertyEqualsArgument(w,sourcePropertyArgumentOf(w,c1),sourcePropertyArgumentOf(w,c2))})
}
func sourceDelayedValNeqImpliesLocNeq(x ResourceDescription,id ResourceID,w *sourceDelayedPropertyWitness)(*Property,bool){
 if !w.known()||id!=PredicateID&&id!=FieldID||!sourceResourceDescriptionKnown(x,id,w.resources){return nil,false}
 op:=w.each.operators
 c1,k:=sourcePropertyChunkVariable("c1",op.cases);if !k{return nil,false}
 c2,k:=sourcePropertyChunkVariable("c2",op.cases);if !k{return nil,false}
 noPerm,k:=sourcePropertyPermissionLiteral(0,op.perm);if !k{return nil,false}
 permNonZero,k:=sourcePropertyAnd(op,
  func()(PropertyExpression[Boolean],bool){return sourcePropertyGreaterThan(op,sourcePropertyPermissionOf(op,c1),sourcePropertyHeldPermission(noPerm))},
  func()(PropertyExpression[Boolean],bool){return sourcePropertyGreaterThan(op,sourcePropertyPermissionOf(op,c2),sourcePropertyHeldPermission(noPerm))},
 );if !k{return nil,false}
 condition,k:=sourcePropertyAnd(op,sourcePropertyHeldBoolean(permNonZero),
  func()(PropertyExpression[Boolean],bool){return sourcePropertyNot(op,func()(PropertyExpression[Boolean],bool){return sourcePropertyEqualsValue(op,sourcePropertyValueOf(op,c1),sourcePropertyValueOf(op,c2))})},
 );if !k{return nil,false}
 expression,k:=sourcePropertyForEach(w.each,c1,c2,func()(PropertyExpression[Boolean],bool){
  return sourcePropertyCheck(op,sourcePropertyHeldBoolean(condition),func()(PropertyExpression[Boolean],bool){return sourceDelayedPropertyArgumentNeq(op,c1,c2)},func()(PropertyExpression[Boolean],bool){return sourcePropertyTrue(op.cases)})
 });if !k{return nil,false}
 description:="Different values imply different arguments"
 return sourceNewDelayedProperty(w,func()(*ForEach,bool){return expression,true},"valNeqImpliesLocNeq",description)
}
func sourceDelayedPermUpperBoundDiseq(x *FieldDescription,w *sourceDelayedPropertyWitness)(*Property,bool){
 if !w.known()||!sourceResourceDescriptionKnown(x,FieldID,w.resources){return nil,false}
 op:=w.each.operators
 c1,k:=sourcePropertyChunkVariable("c1",op.cases);if !k{return nil,false}
 c2,k:=sourcePropertyChunkVariable("c2",op.cases);if !k{return nil,false}
 perm1,k:=sourcePropertyPermissionAccess(op.cases,sourcePropertyHeldChunk(c1));if !k{return nil,false}
 perm2,k:=sourcePropertyPermissionAccess(op.cases,sourcePropertyHeldChunk(c2));if !k{return nil,false}
 greaterThan,k:=sourcePropertyGreaterThan(op,
  func()(PropertyExpression[Permission],bool){return sourcePropertyPlus(op,sourcePropertyHeldPermission(perm1),sourcePropertyHeldPermission(perm2))},
  func()(PropertyExpression[Permission],bool){return sourcePropertyPermissionLiteral(1,op.perm)},
 );if !k{return nil,false}
 neq,k:=sourceDelayedPropertyArgumentNeq(op,c1,c2);if !k{return nil,false}
 description:="Permission sum greater than one implies non-equal receivers"
 // Original Property receiver before its nested ForEach expression.
 return sourceNewDelayedProperty(w,func()(*ForEach,bool){
  return sourcePropertyForEach(w.each,c1,c2,func()(PropertyExpression[Boolean],bool){
   return sourcePropertyCheck(op,sourcePropertyHeldBoolean(greaterThan),sourcePropertyHeldBoolean(neq),func()(PropertyExpression[Boolean],bool){return sourcePropertyTrue(op.cases)})
  })
 },"permUpperBoundDiseq",description)
}
func sourceResourceDelayedProperties(x ResourceDescription,id ResourceID,upper bool,w *sourceDelayedPropertyWitness)(sourcewriterlist.List[*Property],bool){
 var zero sourcewriterlist.List[*Property]
 if !w.known()||!sourceResourceDescriptionKnown(x,id,w.resources)||!w.each.seqModule(){return zero,false}
 switch actual:=x.(type){
 case *PredicateDescription:
  p,k:=sourceDelayedValNeqImpliesLocNeq(actual,id,w);if !k{return zero,false}
  a,k:=sourcearrayseq.WrapSourceRefOne(p,w.wrapOne);if !k{return zero,false};return sourcearrayseq.SourceArrayToList(a)
 case *FieldDescription:
  if upper{
   p,k:=sourceDelayedPermUpperBoundDiseq(actual,w);if !k{return zero,false}
   q,k:=sourceDelayedValNeqImpliesLocNeq(actual,id,w);if !k{return zero,false}
   a,k:=sourcearrayseq.WrapSourceRefPair(p,q,w.wrapPair);if !k{return zero,false};return sourcearrayseq.SourceArrayToList(a)
  }
  p,k:=sourceDelayedValNeqImpliesLocNeq(actual,id,w);if !k{return zero,false}
  a,k:=sourcearrayseq.WrapSourceRefOne(p,w.wrapOne);if !k{return zero,false};return sourcearrayseq.SourceArrayToList(a)
 case *MagicWandDescription:
  if !w.wrapEmpty(){return zero,false};return sourcewriterlist.Nil[*Property](),true
 }
 return zero,false
}
