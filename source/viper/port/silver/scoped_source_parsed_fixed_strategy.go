// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual fixed selected Statement/DomainAxiom product Strategy mapping,
// repeated original lazy Children comparison then changed mirror/meta.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func sourceParsedFixedSlots(n Node)([]any,bool){
 if !sourceParsedProductAdmitted(n){return nil,false}
 switch x:=n.(type){
 case *Assert:return []any{x.Exp()},true
 case *Assume:return []any{x.Exp()},true
 case *Inhale:return []any{x.Exp()},true
 case *Exhale:return []any{x.Exp()},true
 case *Fold:return []any{x.Acc()},true
 case *Unfold:return []any{x.Acc()},true
 case *LocalVarAssign:
    l,ok:=x.Lhs().(*LocalVar);if !ok{return nil,false};return []any{l,x.Rhs()},true
 case *FieldAssign:
    l,ok:=x.Lhs().(*FieldAccess);if !ok{return nil,false};return []any{l,x.Rhs()},true
 case *If:return []any{x.Cond(),x.Thn(),x.Els()},true
 case *Package:return []any{x.Wand(),x.ProofScript()},true
 case *Apply:return []any{x.Exp()},true
 case *Goto:return []any{x.Target()},true
 case *NamedDomainAxiom:return []any{x.Name(),x.Exp()},true
 case *AnonymousDomainAxiom:return []any{x.Exp()},true
 case *UnnamedLocalVarDecl:return []any{x.Typ()},true
 }
 return nil,false
}
func sourceParsedFixedSlotMatches(a,b any)bool{
 switch x:=a.(type){
 case Node:
    y,ok:=b.(Node);return ok&&x==y&&sourcePureFunctionNodeOwned(x)
 case string:
    y,ok:=b.(string);return ok&&x==y
 default:return false
 }
}
func sourceParsedFixedSlotEqual(a,b any,equal func(Node,Node)(bool,bool))(bool,bool){
 switch x:=a.(type){
 case Node:
    y,ok:=b.(Node);if !ok{return false,false};return equal(x,y)
 case string:
    y,ok:=b.(string);if !ok{return false,false};return SourceCauseStringEqual(x,y)
 default:return false,false
 }
}
func sourceRewriteParsedFixedChildren(n Node,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(Node,bool){
 original,known:=sourceParsedFixedSlots(n);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=n.Children();if len(c)!=len(original){return nil,false}
 // Actual original lazy Children strict List.map; native projection
 // is correspondence only. New source List callbacks in field order.
 var mapped,tail *scopedSourceTriggerList[any]
 for i,v:=range c{
    if !sourceParsedFixedSlotMatches(v,original[i]){return nil,false}
    value:=v
    if node,ok:=v.(Node);ok{
        changed,known:=rewrite(node);if !known||!sourcePureFunctionNodeOwned(changed){return nil,false}
        value=changed
    }
    next:=sourceTriggerListCons[any](value,nil)
    if mapped==nil{mapped=next}else{tail.tail=next};tail=next
 }
 c=n.Children();if len(c)!=len(original){return nil,false}
 same:=true;rest:=mapped
 for i,v:=range c{
    if !sourceParsedFixedSlotMatches(v,original[i])||rest==nil{return nil,false}
    same,known=sourceParsedFixedSlotEqual(v,rest.head,equal);if !known{return nil,false}
    if !same{break};rest=rest.tail
 }
 if same{if rest!=nil{return nil,false};return n,true}
 mappedValues:=sourceTriggerListValues(mapped)
 // Original fixed typed primary constructor mirror first then
 // special DomainAxiom second list or ordinary Node metadata.
 if !sourceParsedFixedTypes(n,mappedValues){return nil,false}
 constructor:=RewritableObj.primaryConstructors(n)
 var metadata []any
 if ax,ok:=n.(DomainAxiom);ok{metadata=[]any{ax.Pos(),ax.Info(),ax.DomainName(),ax.ErrT()}}else{metadata=n.GetMetadata()}
 result,ok:=constructor(append(mappedValues,metadata...)).(Node)
 if !ok||reflect.TypeOf(result)!=reflect.TypeOf(n)||!sourceParsedProductAdmitted(result){return nil,false}
 return result,true
}
func sourceParsedFixedTypes(n Node,v []any)bool{
 exp:=func(i int)bool{_,ok:=v[i].(Exp);return ok}
 switch n.(type){
 case *Assert,*Assume,*Inhale,*Exhale,*AnonymousDomainAxiom:return exp(0)
 case *Fold,*Unfold:_,ok:=v[0].(*PredicateAccessPredicate);return ok
 case *LocalVarAssign:_,ok:=v[0].(*LocalVar);return ok&&exp(1)
 case *FieldAssign:_,ok:=v[0].(*FieldAccess);return ok&&exp(1)
 case *If:_,a:=v[1].(*Seqn);_,b:=v[2].(*Seqn);return exp(0)&&a&&b
 case *Package:_,w:=v[0].(*MagicWand);_,s:=v[1].(*Seqn);return w&&s
 case *Apply:_,ok:=v[0].(*MagicWand);return ok
 case *Goto:_,ok:=v[0].(string);return ok
 case *NamedDomainAxiom:_,ok:=v[0].(string);return ok&&exp(1)
 case *UnnamedLocalVarDecl:_,ok:=v[0].(Type);return ok
 default:return false
 }
}
func sourceRewriteParsedDomainFuncChildren(x *DomainFunc,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*DomainFunc,bool){
 if !scopedSourceDomainFuncKnown(x)||!x.sourceDomainFunc.parsed||rewrite==nil||equal==nil{return nil,false}
 o:=x.sourceDomainFunc
 c:=x.Children();if len(c)!=5||!sourceCallableNameSlot(c[0],x.name){return nil,false}
 args,known:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,AnyLocalVarDecl](o.parsedArgs);if !known||!sourceProgramMetadataSlot(c[1],x.formalArgs,args){return nil,false}
 typ,ok:=c[2].(Type);if !ok||typ!=x.typ{return nil,false}
 unique,ok:=c[3].(bool);if !ok||unique!=x.unique{return nil,false}
 interp,ok:=c[4].(rt.Option[string]);if !ok||!sourceParsedDomainFuncInterpretationMatches(interp,o.interpretation){return nil,false}
 mappedArgs,known:=sourceParsedStrategyMap(o.parsedArgs,rewrite);if !known{return nil,false}
 mappedType,known:=sourceCallableRewriteValue(typ,rewrite);if !known{return nil,false}
 mappedInterp:=sourceoption.None[string]();if o.interpretation.IsDefined(){mappedInterp=sourceoption.Some(o.interpretation.Get())}
 c=x.Children();if len(c)!=5||!sourceCallableNameSlot(c[0],x.name){return nil,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known{return nil,false}
 if same{
    if !sourceProgramMetadataSlot(c[1],x.formalArgs,args){return nil,false}
    same,known=sourceParsedStrategyEqual(o.parsedArgs,mappedArgs,equal);if !known{return nil,false}
 }
 if same{
    typ,ok:=c[2].(Type);if !ok||typ!=x.typ{return nil,false}
    same,known=equal(typ,mappedType);if !known{return nil,false}
 }
 if same{
    u,ok:=c[3].(bool);if !ok||u!=x.unique{return nil,false}
    i,ok:=c[4].(rt.Option[string]);if !ok||!sourceParsedDomainFuncInterpretationMatches(i,o.interpretation){return nil,false}
    if !sourceoption.Same(o.interpretation,mappedInterp){
        if o.interpretation.IsEmpty()||mappedInterp.IsEmpty(){return nil,false}
        same,known=SourceCauseStringEqual(o.interpretation.Get(),mappedInterp.Get());if !known{return nil,false}
    }
 }
 if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 return NewScopedSourceParsedDomainFunc(x.name,mappedArgs,mappedType,unique,mappedInterp,x.Pos(),x.Info(),x.DomainName(),x.ErrT())
}
