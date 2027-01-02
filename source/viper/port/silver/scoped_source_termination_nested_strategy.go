// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala34–37 and Strategy.scala454–503.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceNestedSlimContext struct{owner *sourceNestedSlim}
func(c *sourceNestedSlimContext)addAncestor(Node)*sourceNestedSlimContext{return c}
func(c *sourceNestedSlimContext)replaceNode(Node)*sourceNestedSlimContext{return c}
type sourceNestedSlimPair struct{node Node;context *sourceNestedSlimContext}
type sourceNestedSlimNoContext struct{_ byte}
func(*sourceNestedSlimNoContext)get(s *sourceNestedSlim)*sourceNestedSlimContext{return &sourceNestedSlimContext{s}}
type sourceNestedSlimRule struct{owner *sourceNestedSlim}
type sourceNestedSlim struct{
 wrapper *SlimStrategy[Node];base *NestedPredicatesBase
 mode *rt.EnumValue;force bool
 defaultContext sourceoption.Option[*sourceNestedSlimContext]
 noRecursion *sourceRefuteNoRecursion
 ruleOwner *sourceNestedSlimRule
 active map[Node]bool
}
func sourceNewNestedSlim(b *NestedPredicatesBase)*SlimStrategy[Node]{
 wrapper:=&SlimStrategy[Node]{};wrapper.InitSelf(wrapper)
 mode:=Traverse.TopDown();wrapper.traversionMode=mode
 s:=&sourceNestedSlim{wrapper:wrapper,base:b,mode:mode,defaultContext:sourceoption.None[*sourceNestedSlimContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 s.ruleOwner=&sourceNestedSlimRule{s}
 factory:=&sourceNestedSlimNoContext{}
 s.defaultContext=sourceoption.Some(factory.get(s));s.mode=Traverse.BottomUp();wrapper.traversionMode=s.mode
 wrapper.sourceTerminationNested=s
 return wrapper
}
func sourceNestedSlimOwner(b *NestedPredicatesBase)(*sourceNestedSlim,bool){
 if _,k:=sourceNestedPredicatesFields(b);!k{return nil,false}
 v,k:=b.addNestedPredicateInformation.GetQualified(func()(Strategy[Node,SimpleContext[Node]],bool){return sourceNewNestedSlim(b),true},func(v Strategy[Node,SimpleContext[Node]])bool{
   w,k:=v.(*SlimStrategy[Node]);if !k||w==nil||w.sourceTerminationNested==nil{return false}
   o:=w.sourceTerminationNested
   return o.base==b&&o.wrapper==w&&o.mode==Traverse.BottomUp()&&w.traversionMode==o.mode&&!o.force&&!w.shouldForceCopy&&o.ruleOwner!=nil&&o.ruleOwner.owner==o&&o.defaultContext.Known()&&o.defaultContext.IsDefined()&&o.defaultContext.Get().owner==o&&o.noRecursion!=nil
 });if !k{return nil,false}
 return v.(*SlimStrategy[Node]).sourceTerminationNested,true
}
func(s *sourceNestedSlim)rule(n Node,c *sourceNestedSlimContext)(*sourceNestedSlimPair,bool){
 if c==nil||c.owner!=s||s.ruleOwner==nil||s.ruleOwner.owner!=s{return nil,false}
 probe:=&sourceNestedSlimPair{n,c}
 if _,match:=probe.node.(*Unfold);!match{return &sourceNestedSlimPair{n,c},true}
 input:=&sourceNestedSlimPair{n,c}
 x:=input.node.(*Unfold)
 out,k:=sourceNestedGenerateUnfold(s.base,x.Acc());if !k{return nil,false}
 pair:=&sourceNestedSlimPair{out,input.context}
 return &sourceNestedSlimPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceNestedSlimList[A any](s *sourceNestedSlim,c *sourceNestedSlimContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourceNestedSlimVector[A any](s *sourceNestedSlim,c *sourceNestedSlimContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourceNestedSlim)slot(v any,c *sourceNestedSlimContext)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourceNestedSlimList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceNestedSlimVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceNestedSlimList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceNestedSlimVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceNestedSlimList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceNestedSlimVector(s,c,x)
 case sourcewriterlist.List[Stmt]:return sourceNestedSlimList(s,c,x)
 case sourcewriterlist.List[Declaration]:return sourceNestedSlimList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourceNestedSlimVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourceNestedSlimVector(s,c,x)
 case sourceoption.Option[Exp]:
    if !x.Known(){return nil,false};if x.IsEmpty(){return x,true};r,k:=s.visit(x.Get(),c);if !k{return nil,false};e,k:=r.(Exp);if !k{return nil,false};return sourceoption.Some(e),true
 case sourceoption.Option[*Seqn]:
    if !x.Known(){return nil,false};if x.IsEmpty(){return x,true};r,k:=s.visit(x.Get(),c);if !k{return nil,false};seq,k:=r.(*Seqn);if !k{return nil,false};return sourceoption.Some(seq),true
 case *sourceTerminationTypeListMap:return sourceTerminationListMapRewrite(x,s.noRecursion.contains,func(n Node)(Node,bool){return s.visit(n,c)})
 case ScopedSourceDomainTypeMap0:if !x.known(){return nil,false};return ScopedSourceDomainEmptyTypeMap(),true
 case string,bool:return x,true
 default:return nil,false
 }
}
func(s *sourceNestedSlim)children(n Node,c *sourceNestedSlimContext)(Node,bool){
 // Original default recurseFunc.lift returns None, all children.
 rec:=sourceoption.None[sourcewriterlist.List[Node]]()
 if rec.IsDefined(){return nil,false}
 children,k:=sourceTerminationPrimaryChildren(n);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){return s.slot(v,c)});if !k{return nil,false}
 orig,k:=sourceTerminationPrimaryChildren(n);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(orig,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 if same{return n,true}
 switch n.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:return sourcePIExpressionChanged(n,mapped)
 case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*Assert,*Assume,*Inhale,*Exhale,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:return sourcePIFixedChanged(n,mapped)
 case *NewStmt,*MethodCall,*LocalVarAssign,*FieldAssign,*Fold,*Unfold,*Package,*Apply,*Label,*Quasihavoc,*Quasihavocall:return sourcePIStatementChanged(n,mapped)
 default:return sourceTerminationChangedConstructor(n,mapped)
 }
}
func(s *sourceNestedSlim)visit(n Node,c *sourceNestedSlimContext)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]||c==nil||c.owner!=s{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 nc:=c.addAncestor(n)
 next,k:=s.children(n,nc);if !k{return nil,false}
 // Original BottomUp independently replaces context node before
 // probe/application, and never recurses into the rule result.
 pair,k:=s.rule(next,nc.replaceNode(next));if !k{return nil,false}
 return pair.node,true
}
func sourceNestedAddInformation(b *NestedPredicatesBase,n Stmt)(Stmt,bool){
 s,k:=sourceNestedSlimOwner(b);if !k{return nil,false}
 s.wrapper.changed=false
 r,k:=s.visit(n,s.defaultContext.Get());if !k{return nil,false}
 s.wrapper.changed=r!=n;if s.wrapper.changed{r.InitProperties()}
 v,k:=r.(Stmt);return v,k
}
