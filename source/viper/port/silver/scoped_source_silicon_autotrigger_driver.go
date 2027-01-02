// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original DefaultMainVerifier.scala189–210 / Ast.scala Node.transform / Strategy.scala454–503.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceSiliconAutoSlimContext struct{owner *sourceSiliconAutoSlim}
type sourceSiliconAutoSlimNoContext struct{_ byte}
func(*sourceSiliconAutoSlimNoContext)get(s *sourceSiliconAutoSlim)*sourceSiliconAutoSlimContext{return &sourceSiliconAutoSlimContext{s}}
func(c *sourceSiliconAutoSlimContext)addAncestor(Node)*sourceSiliconAutoSlimContext{return c}
func(c *sourceSiliconAutoSlimContext)replaceNode(Node)*sourceSiliconAutoSlimContext{return c}
type sourceSiliconAutoSlimPair struct{node Node;context *sourceSiliconAutoSlimContext}
type sourceSiliconAutoSlimRule struct{state *sourceSiliconAutoTriggerRule}
type sourceSiliconAutoSlim struct{
 mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourceSiliconAutoSlimContext]
 noRecursion *sourceRefuteNoRecursion
 recursion func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool)
 rule *sourceSiliconAutoSlimRule
 active map[Node]bool
}
func sourceNewSiliconAutoSlim(state *sourceSiliconAutoTriggerRule)*sourceSiliconAutoSlim{
 s:=&sourceSiliconAutoSlim{mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceSiliconAutoSlimContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 s.recursion=func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool){return sourceoption.None[sourcewriterlist.List[any]](),true}
 s.rule=&sourceSiliconAutoSlimRule{state}
 factory:=&sourceSiliconAutoSlimNoContext{}
 s.defaultContext=sourceoption.Some(factory.get(s))
 s.mode=Traverse.BottomUp()
 return s
}
type sourceSiliconAutoTriggerRule struct{
 self *sourceSiliconAutoTriggerRule
 reporter func()(Reporter,bool)
 simpleName func(QuantifiedExp)(string,bool)
 report func(Reporter,Message)bool
}
func(r *sourceSiliconAutoTriggerRule)known()bool{return r!=nil&&r.self==r&&r.reporter!=nil&&r.simpleName!=nil&&r.report!=nil}
func sourceSiliconAutoTriggerMatch(n Node)(bool,bool){
 switch x:=n.(type){case *Forall:return sourceQuantifiedPure(x);case *Exists:return true,true}
 return false,true
}
func(r *sourceSiliconAutoTriggerRule)apply(n Node)(Node,bool){
 q,k:=n.(QuantifiedExp);if !k||!r.known(){return nil,false}
 result,k:=ScopedSourceSiliconStandardAutoTrigger(q);if !k{return nil,false}
 // Original independent res.triggers.isEmpty after standard helper.
 // Selected nonempty branch: warning branch must remain held.
 nonempty,k:=sourceSiliconQuantifierTriggersNonEmpty(result);if !k||!nonempty{return nil,false}
 reporter,k:=r.reporter();if !k||reporter==nil{return nil,false}
 message,k:=ScopedSourceSiliconChosenTriggersMessage(result,q,r.simpleName);if !k||!r.report(reporter,message){return nil,false}
 return result,true
}
func(s *sourceSiliconAutoSlim)executeRule(n Node,c *sourceSiliconAutoSlimContext)(*sourceSiliconAutoSlimPair,bool){
 if c==nil||c.owner!=s||s.rule==nil||!s.rule.state.known(){return nil,false}
 probe:=&sourceSiliconAutoSlimPair{n,c}
 match,k:=sourceSiliconAutoTriggerMatch(probe.node);if !k{return nil,false}
 if !match{return &sourceSiliconAutoSlimPair{n,c},true}
 // Original independent application probe guard again (Forall.isPure
 // same Lazy), then actual body and separate replaceNode tuple.
 input:=&sourceSiliconAutoSlimPair{n,c}
 match,k=sourceSiliconAutoTriggerMatch(input.node);if !k||!match{return nil,false}
 next,k:=s.rule.state.apply(input.node);if !k{return nil,false}
 pair:=&sourceSiliconAutoSlimPair{next,input.context}
 return &sourceSiliconAutoSlimPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceSiliconAutoRewriteList[A any](s *sourceSiliconAutoSlim,c *sourceSiliconAutoSlimContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){
   var no A;node,ok:=any(a).(Node);if !ok{return no,false};next,k:=s.visit(node,c);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(next)
 })
}
func sourceSiliconAutoRewriteVector[A any](s *sourceSiliconAutoSlim,c *sourceSiliconAutoSlimContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(n A)(A,bool){
   var no A;node,ok:=any(n).(Node);if !ok{return no,false};next,k:=s.visit(node,c);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(next)
 })
}
func(s *sourceSiliconAutoSlim)rewriteSlot(v any,c *sourceSiliconAutoSlimContext)(any,bool){
 if n,ok:=v.(Node);ok{return s.visit(n,c )}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[*LocalVar]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVar]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceSiliconAutoRewriteVector(s,c,x)
 case *sourceTerminationTypeListMap:return sourceTerminationListMapRewrite(x,s.noRecursion.contains,func(n Node)(Node,bool){return s.visit(n,c)})
 case ScopedSourceDomainTypeMap0:
   // Original empty immutable Map.map: zero tuple callbacks then
   // actual Map factory canonical empty result, no arbitrary raw map.
   if !x.known(){return nil,false};return ScopedSourceDomainEmptyTypeMap(),true
 case sourcewriterlist.List[*DomainFunc]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewriterlist.List[DomainAxiom]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewriterlist.List[*TypeVar]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewriterlist.List[AnyLocalVarDecl]:return sourceSiliconAutoRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*DomainFunc]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[DomainAxiom]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*TypeVar]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]:return sourceSiliconAutoRewriteVector(s,c,x)
 case sourceoption.Option[*sourceInterpretationMap]:
   if !x.Known()||!x.IsEmpty(){return nil,false};return x,true
 case sourceoption.Option[string]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   v,k:=s.rewriteSlot(x.Get(),c);if !k{return nil,false};text,k:=v.(string);if !k{return nil,false};return sourceoption.Some(text),true
 case bool:return x,true
 case sourcewriterlist.List[*Domain]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[*Field]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[*Function]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[*Predicate]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[*Method]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[ExtensionMember]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[*LocalVarDecl]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[Declaration]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[Exp]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewriterlist.List[Stmt]:return sourceSiliconAutoRewriteList(s,c,x )
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceSiliconAutoRewriteVector(s,c,x )
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceSiliconAutoRewriteVector(s,c,x )
 case sourceoption.Option[Exp]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   result,k:=s.visit(x.Get(),c );if !k{return nil,false};e,k:=result.(Exp);if !k{return nil,false};return sourceoption.Some(e),true
 case sourceoption.Option[*Seqn]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   result,k:=s.visit(x.Get(),c );if !k{return nil,false};body,k:=result.(*Seqn);if !k{return nil,false};return sourceoption.Some(body),true
 case string:return x,true
 }
 return nil,false
}
func(s *sourceSiliconAutoSlim)visit(n Node,context *sourceSiliconAutoSlimContext)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 c:=context.addAncestor(n)
 // This original strategy has default no recursor; lift gives None,
 // the fold's default predicate allows all primary slots.
 rec,k:=s.recursion(n);if !k||!rec.Known()||rec.IsDefined(){return nil,false}
 allowed:=func(any)bool{return true}
 children,k:=sourceTerminationPrimaryChildren(n);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
   if !allowed(v){return v,true}
   return s.rewriteSlot(v,c)
 });if !k{return nil,false}
 original,k:=sourceTerminationPrimaryChildren(n);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(original,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 next:=n
 if !same{
   switch n.(type){
   case *Predicate,*Domain,*NamedDomainAxiom,*AnonymousDomainAxiom:next,k=sourcePIMemberChanged(n,mapped)
   case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:next,k=sourcePIExpressionChanged(n,mapped)
   case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*Assert,*Assume,*Inhale,*Exhale,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:next,k=sourcePIFixedChanged(n,mapped)
   case *NewStmt,*MethodCall,*LocalVarAssign,*FieldAssign,*Fold,*Unfold,*Package,*Apply,*Label,*Quasihavoc,*Quasihavocall:next,k=sourcePIStatementChanged(n,mapped)
   default:next,k=sourceTerminationChangedConstructor(n,mapped)
   }
   if !k{return nil,false}
 }
 pair,k:=s.executeRule(next,c.replaceNode(next));if !k{return nil,false}
 return pair.node,true
}
func ScopedSourceSiliconAutoTriggerProgram(input *Program,reporter func()(Reporter,bool),simpleName func(QuantifiedExp)(string,bool),report func(Reporter,Message)bool)(*Program,bool){
 if _,k:=ScopedSourceProgramFieldsOf(input);!k||reporter==nil||simpleName==nil||report==nil{return nil,false}
 state:=&sourceSiliconAutoTriggerRule{reporter:reporter,simpleName:simpleName,report:report};state.self=state
 s:=sourceNewSiliconAutoSlim(state)
 if s.mode!=Traverse.BottomUp()||s.force||!s.defaultContext.Known()||s.defaultContext.IsEmpty(){return nil,false}
 s.changed=false
 node,k:=s.visit(input,s.defaultContext.Get());if !k{return nil,false}
 s.changed=node!=input
 if s.changed{node.InitProperties()}
 result,k:=node.(*Program);return result,k
}
