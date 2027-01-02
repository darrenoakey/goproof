// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala137–190 Node.transform TopDown, selected source.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceRemovePermContext struct{owner *sourceRemovePermStrategy}
func(c *sourceRemovePermContext)addAncestor(Node)*sourceRemovePermContext{return c}
func(c *sourceRemovePermContext)replaceNode(Node)*sourceRemovePermContext{return c}
type sourceRemovePermPair struct{node Node;context *sourceRemovePermContext}
type sourceRemovePermNoContext struct{_ byte}
func(*sourceRemovePermNoContext)get(s *sourceRemovePermStrategy)*sourceRemovePermContext{return &sourceRemovePermContext{s}}
type sourceRemovePermStrategy struct{
 mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourceRemovePermContext]
 noRecursion *sourceRefuteNoRecursion
 active map[Node]bool
}
func sourceNewRemovePermStrategy()*sourceRemovePermStrategy{
 s:=&sourceRemovePermStrategy{mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceRemovePermContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 factory:=&sourceRemovePermNoContext{}
 s.defaultContext=sourceoption.Some(factory.get(s));s.mode=Traverse.TopDown();return s
}
func(s *sourceRemovePermStrategy)rule(n Node,c *sourceRemovePermContext)(*sourceRemovePermPair,bool){
 probe:=&sourceRemovePermPair{n,c}
 matched,k:=sourceTerminationRemovePermRuleDefined(probe.node);if !k{return nil,false}
 if !matched{return &sourceRemovePermPair{n,c},true}
 input:=&sourceRemovePermPair{n,c}
 // AddArtificialContext.apply invokes actual PF apply, not another
 // isDefinedAt outside the original generated case matching.
 out,k:=sourceTerminationRemovePermRuleApply(input.node,sourceTerminationRemovePermissionsNode);if !k{return nil,false}
 pair:=&sourceRemovePermPair{out,input.context}
 return &sourceRemovePermPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceRemovePermList[A any](s *sourceRemovePermStrategy,c *sourceRemovePermContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourceRemovePermVector[A any](s *sourceRemovePermStrategy,c *sourceRemovePermContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourceRemovePermStrategy)slot(v any,c *sourceRemovePermContext)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourceRemovePermList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceRemovePermVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceRemovePermList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceRemovePermVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceRemovePermList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceRemovePermVector(s,c,x)
 case sourcewriterlist.List[Stmt]:return sourceRemovePermList(s,c,x)
 case sourcewriterlist.List[Declaration]:return sourceRemovePermList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourceRemovePermVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourceRemovePermVector(s,c,x)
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
func(s *sourceRemovePermStrategy)visit(n Node,c *sourceRemovePermContext)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]||c==nil||c.owner!=s{return nil,false};s.active[n]=true;defer delete(s.active,n)
 pair,k:=s.rule(n,c.addAncestor(n));if !k{return nil,false};next:=pair.node
 skip,k=s.noRecursion.contains(next);if !k{return nil,false};if skip{return next,true}
 if next!=n{if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)}
 // Original default recursionFunc.lift returns None, all children.
 rec:=sourceoption.None[sourcewriterlist.List[Node]]()
 if rec.IsDefined(){return nil,false}
 children,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){return s.slot(v,pair.context)});if !k{return nil,false}
 orig,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(orig,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 if same{return next,true}
 switch next.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:return sourcePIExpressionChanged(next,mapped)
 case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*Assert,*Assume,*Inhale,*Exhale,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:return sourcePIFixedChanged(next,mapped)
 case *NewStmt,*MethodCall,*LocalVarAssign,*FieldAssign,*Fold,*Unfold,*Package,*Apply,*Label,*Quasihavoc,*Quasihavocall:return sourcePIStatementChanged(next,mapped)
 default:return sourceTerminationChangedConstructor(next,mapped)
 }
}
func sourceTerminationRemovePermissionsNode(n Node)(Node,bool){
 s:=sourceNewRemovePermStrategy()
 s.changed=false
 r,k:=s.visit(n,s.defaultContext.Get());if !k{return nil,false}
 s.changed=r!=n;if s.changed{r.InitProperties()};return r,true
}
func sourceTerminationRemovePermissionsMethod(m *Method)(*Method,bool){
 r,k:=sourceTerminationRemovePermissionsNode(m);if !k{return nil,false};v,k:=r.(*Method);return v,k
}
