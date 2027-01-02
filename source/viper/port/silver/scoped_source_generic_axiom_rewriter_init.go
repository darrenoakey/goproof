// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original GenericAxiomRewriter eager TriggerSet eta field.
package silver
type sourceGenericAxiomRewriterInitial struct{base,self,triggerSet any;known func(any)bool}
func ScopedSourceInitGenericAxiomRewriter[Typ,E,V,Q,TEq,TAnd,TImplies,P,M,T any](b *GenericAxiomRewriterBase[Typ,E,V,Q,TEq,TAnd,TImplies,P,M,T],self any,eta func()(any,bool),known func(any)bool)bool{
 if b==nil||b.sourceInitial!=nil||!sourceGenericTriggerSelfSame(self,b.Self())||eta==nil||known==nil{return false}
 t,k:=eta();if !k||!known(t){return false}
 b.sourceInitial=&sourceGenericAxiomRewriterInitial{b,self,t,known};return ScopedSourceGenericAxiomRewriterKnown(b,self)
}
func ScopedSourceGenericAxiomRewriterKnown[Typ,E,V,Q,TEq,TAnd,TImplies,P,M,T any](b *GenericAxiomRewriterBase[Typ,E,V,Q,TEq,TAnd,TImplies,P,M,T],self any)bool{
 if b==nil||b.sourceInitial==nil{return false};o:=b.sourceInitial
 return sourceGenericTriggerSelfSame(o.base,b)&&sourceGenericTriggerSelfSame(o.self,self)&&sourceGenericTriggerSelfSame(b.Self(),self)&&o.known!=nil&&o.known(o.triggerSet)
}
func(b *GenericAxiomRewriterBase[Typ,E,V,Q,TEq,TAnd,TImplies,P,M,T])requireOrdinarySourceAxiomRewriter(){if b.sourceInitial!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"selected GenericAxiomRewriter native method held"})}}
