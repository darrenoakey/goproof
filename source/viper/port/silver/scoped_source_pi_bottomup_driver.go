// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PredicateInstancePlugin.scala79–92 and Strategy.scala454–503.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourcePISlimContext struct{owner *sourcePISlim}
type sourcePISlimNoContext struct{_ byte}
func(*sourcePISlimNoContext)get(s *sourcePISlim)*sourcePISlimContext{return &sourcePISlimContext{s}}
func(c *sourcePISlimContext)addAncestor(Node)*sourcePISlimContext{return c}
func(c *sourcePISlimContext)replaceNode(Node)*sourcePISlimContext{return c}
type sourcePISlimPair struct{node Node;context *sourcePISlimContext}
type sourcePISlimRule struct{state *sourcePIFunctionState}
type sourcePISlim struct{
 mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourcePISlimContext]
 noRecursion *sourceRefuteNoRecursion
 recursion func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool)
 rule *sourcePISlimRule
 active map[Node]bool
}
func sourceNewPISlim(state *sourcePIFunctionState)*sourcePISlim{
 s:=&sourcePISlim{mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourcePISlimContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 s.recursion=func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool){return sourceoption.None[sourcewriterlist.List[any]](),true}
 s.rule=&sourcePISlimRule{state}
 factory:=&sourcePISlimNoContext{}
 s.defaultContext=sourceoption.Some(factory.get(s))
 s.mode=Traverse.BottomUp()
 return s
}
func(s *sourcePISlim)executeRule(n Node,c *sourcePISlimContext)(*sourcePISlimPair,bool){
 if c==nil||c.owner!=s||s.rule==nil{return nil,false}
 // Original Rule probes with a fresh pair; only matching rule body
 // runs in independent application, then fresh (node, context).
 probe:=&sourcePISlimPair{n,c}
 switch probe.node.(type){case *PredicateInstance,*Program:default:return &sourcePISlimPair{n,c},true}
 input:=&sourcePISlimPair{n,c}
 next,k:=sourcePIBottomUpRule(s.rule.state,input.node);if !k{return nil,false}
 pair:=&sourcePISlimPair{next,input.context}
 return &sourcePISlimPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourcePIRewriteList[A any](s *sourcePISlim,c *sourcePISlimContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){
   var no A;node,ok:=any(a).(Node);if !ok{return no,false};next,k:=s.visit(node,c);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(next)
 })
}
func sourcePIRewriteVector[A any](s *sourcePISlim,c *sourcePISlimContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(n A)(A,bool){
   var no A;node,ok:=any(n).(Node);if !ok{return no,false};next,k:=s.visit(node,c);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(next)
 })
}
func(s *sourcePISlim)rewriteSlot(v any,c *sourcePISlimContext)(any,bool){
 if n,ok:=v.(Node);ok{return s.visit(n,c )}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[*LocalVar]:return sourcePIRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVar]:return sourcePIRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourcePIRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourcePIRewriteVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourcePIRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourcePIRewriteVector(s,c,x)
 case *sourceTerminationTypeListMap:return sourceTerminationListMapRewrite(x,s.noRecursion.contains,func(n Node)(Node,bool){return s.visit(n,c)})
 case ScopedSourceDomainTypeMap0:
   // Original empty immutable Map.map: zero tuple callbacks then
   // actual Map factory canonical empty result, no arbitrary raw map.
   if !x.known(){return nil,false};return ScopedSourceDomainEmptyTypeMap(),true
 case sourcewriterlist.List[*DomainFunc]:return sourcePIRewriteList(s,c,x)
 case sourcewriterlist.List[DomainAxiom]:return sourcePIRewriteList(s,c,x)
 case sourcewriterlist.List[*TypeVar]:return sourcePIRewriteList(s,c,x)
 case sourcewriterlist.List[AnyLocalVarDecl]:return sourcePIRewriteList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*DomainFunc]:return sourcePIRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[DomainAxiom]:return sourcePIRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*TypeVar]:return sourcePIRewriteVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]:return sourcePIRewriteVector(s,c,x)
 case sourceoption.Option[*sourceInterpretationMap]:
   if !x.Known()||!x.IsEmpty(){return nil,false};return x,true
 case sourceoption.Option[string]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   v,k:=s.rewriteSlot(x.Get(),c);if !k{return nil,false};text,k:=v.(string);if !k{return nil,false};return sourceoption.Some(text),true
 case bool:return x,true
 case sourcewriterlist.List[*Domain]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[*Field]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[*Function]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[*Predicate]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[*Method]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[ExtensionMember]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[*LocalVarDecl]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[Declaration]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[Exp]:return sourcePIRewriteList(s,c,x )
 case sourcewriterlist.List[Stmt]:return sourcePIRewriteList(s,c,x )
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourcePIRewriteVector(s,c,x )
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourcePIRewriteVector(s,c,x )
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
func(s *sourcePISlim)visit(n Node,context *sourcePISlimContext)(Node,bool){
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
func sourcePIBeforeVerify(plugin *PredicateInstancePlugin,input *Program)(*Program,bool){
 state,k:=sourceNewPIFunctionState(plugin,input);if !k{return nil,false}
 s:=sourceNewPISlim(state)
 if s.mode!=Traverse.BottomUp()||s.force||!s.defaultContext.Known()||s.defaultContext.IsEmpty(){return nil,false}
 s.changed=false
 node,k:=s.visit(input,s.defaultContext.Get());if !k{return nil,false}
 s.changed=node!=input
 if s.changed{node.InitProperties()}
 result,k:=node.(*Program);return result,k
}
