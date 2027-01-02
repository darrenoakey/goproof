// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Sanitizer.scala120–155, StrategyBuilder.RewriteNodeAndContext.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceSanitizerContextC struct{ancestors sourcewriterlist.List[Node];c *sourceSanitizerContext;owner *sourceSanitizerStrategy}
func(c *sourceSanitizerContextC)addAncestor(n Node)*sourceSanitizerContextC{return &sourceSanitizerContextC{sourcewriterlist.Concat(c.ancestors,sourcewriterlist.Literal(n)),c.c,c.owner}}
func(c *sourceSanitizerContextC)replaceNode(n Node)*sourceSanitizerContextC{return &sourceSanitizerContextC{sourcewriterlist.Concat(sourcewriterlist.DropRightOne(c.ancestors),sourcewriterlist.Literal(n)),c.c,c.owner}}
func(c *sourceSanitizerContextC)updateContext(v *sourceSanitizerContext)*sourceSanitizerContextC{return &sourceSanitizerContextC{c.ancestors,v,c.owner}}
type sourceSanitizerInnerPair struct{node Node;context *sourceSanitizerContext}
type sourceSanitizerOuterPair struct{node Node;context *sourceSanitizerContextC}
type sourceSanitizerPartialContext struct{c *sourceSanitizerContext;ancestors sourcewriterlist.List[Node]}
func(p *sourceSanitizerPartialContext)get(s *sourceSanitizerStrategy)*sourceSanitizerContextC{return &sourceSanitizerContextC{p.ancestors,p.c,s}}
type sourceSanitizerStrategy struct{
 mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourceSanitizerContextC]
 noRecursion *sourceRefuteNoRecursion
 active map[Node]bool
}
func sourceNewSanitizerStrategy(c *sourceSanitizerContext)*sourceSanitizerStrategy{
 s:=&sourceSanitizerStrategy{mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceSanitizerContextC](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 p:=&sourceSanitizerPartialContext{c,sourcewriterlist.Nil[Node]()}
 s.defaultContext=sourceoption.Some(p.get(s));s.mode=Traverse.TopDown();return s
}
func sourceSanitizerRuleDefined(p *sourceSanitizerInnerPair)(bool,bool){
 if p==nil||p.context==nil||!sourcePureFunctionNodeOwned(p.node){return false,false}
 switch x:=p.node.(type){
 case *Let,QuantifiedExp:return true,true
 case *LocalVarDecl:return p.context.renaming.Contains(x.Name())
 case *LocalVar:
    matched,k:=p.context.renaming.Contains(x.Name());if !k||matched{return matched,k}
    return p.context.replacements.Contains(x.Name())
 default:return false,true
 }
}
func sourceSanitizerRuleApply(p *sourceSanitizerInnerPair)(*sourceSanitizerInnerPair,bool){
 if p==nil||p.context==nil{return nil,false};c:=p.context
 switch x:=p.node.(type){
 case *Let:
    letContext,k:=sourceSanitizerCalculate(x,c);if !k{return nil,false}
    d,k:=sourceSanitizerRewriteNode(x.Variable(),letContext);if !k{return nil,false};variable,k:=d.(*LocalVarDecl);if !k{return nil,false}
    e,k:=sourceSanitizerRewriteNode(x.Exp(),c);if !k{return nil,false};exp,k:=e.(Exp);if !k{return nil,false}
    b,k:=sourceSanitizerRewriteNode(x.Body(),letContext);if !k{return nil,false};body,k:=b.(Exp);if !k{return nil,false}
    r,k:=sourceNewSilverLet(variable,exp,body,x.Pos(),x.Info(),x.ErrT());if !k{return nil,false};return &sourceSanitizerInnerPair{r,c},true
 case QuantifiedExp:
    next,k:=sourceSanitizerCalculate(x,c);if !k{return nil,false};return &sourceSanitizerInnerPair{x,next},true
 case *LocalVarDecl:
    // Independent original PF application re-evaluates guard.
    exists,k:=c.renaming.Contains(x.Name());if !k||!exists{return nil,false}
    name,k:=c.renaming.ApplyQualified(x.Name());if !k{return nil,false}
    return &sourceSanitizerInnerPair{NewLocalVarDecl(name,x.Typ(),x.Pos(),x.Info(),x.ErrT()),c},true
 case *LocalVar:
    renamed,k:=c.renaming.Contains(x.Name());if !k{return nil,false}
    if renamed{
       name,k:=c.renaming.ApplyQualified(x.Name());if !k{return nil,false}
       return &sourceSanitizerInnerPair{NewLocalVar(name,x.Typ(),x.Pos(),x.Info(),x.ErrT()),c},true
    }
    replaced,k:=c.replacements.Contains(x.Name());if !k||!replaced{return nil,false}
    n,k:=c.replacements.ApplyQualified(x.Name());if !k{return nil,false}
    context,k:=sourceSanitizerReplacementContext(n,c);if !k{return nil,false}
    return &sourceSanitizerInnerPair{n,context},true
 default:return nil,false
 }
}
func(s *sourceSanitizerStrategy)rule(n Node,c *sourceSanitizerContextC)(*sourceSanitizerOuterPair,bool){
 probe:=&sourceSanitizerOuterPair{n,c}
 inner:=&sourceSanitizerInnerPair{probe.node,probe.context.c}
 matched,k:=sourceSanitizerRuleDefined(inner);if !k{return nil,false};if !matched{return &sourceSanitizerOuterPair{n,c},true}
 input:=&sourceSanitizerOuterPair{n,c}
 // Wrapper application repeats inner guard before independent PF apply.
 guard:=&sourceSanitizerInnerPair{input.node,input.context.c}
 matched,k=sourceSanitizerRuleDefined(guard);if !k||!matched{return nil,false}
 result,k:=sourceSanitizerRuleApply(&sourceSanitizerInnerPair{input.node,input.context.c});if !k{return nil,false}
 wrapped:=&sourceSanitizerOuterPair{result.node,c.updateContext(result.context)}
 return &sourceSanitizerOuterPair{wrapped.node,wrapped.context.replaceNode(wrapped.node)},true
}
func sourceSanitizerList[A any](s *sourceSanitizerStrategy,c *sourceSanitizerContextC,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourceSanitizerVector[A any](s *sourceSanitizerStrategy,c *sourceSanitizerContextC,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourceSanitizerStrategy)slot(v any,c *sourceSanitizerContextC)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourceSanitizerList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceSanitizerVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceSanitizerList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceSanitizerVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceSanitizerList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceSanitizerVector(s,c,x)
 case sourceoption.Option[Exp]:
    if !x.Known(){return nil,false};if x.IsEmpty(){return x,true};r,k:=s.visit(x.Get(),c);if !k{return nil,false};e,k:=r.(Exp);if !k{return nil,false};return sourceoption.Some(e),true
 case *sourceTerminationTypeListMap:return sourceTerminationListMapRewrite(x,s.noRecursion.contains,func(n Node)(Node,bool){return s.visit(n,c)})
 case ScopedSourceDomainTypeMap0:if !x.known(){return nil,false};return ScopedSourceDomainEmptyTypeMap(),true
 case string,bool:return x,true
 default:return nil,false
 }
}
func(s *sourceSanitizerStrategy)visit(n Node,c *sourceSanitizerContextC)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]||c==nil||c.owner!=s{return nil,false};s.active[n]=true;defer delete(s.active,n)
 pair,k:=s.rule(n,c.addAncestor(n));if !k{return nil,false};next:=pair.node
 skip,k=s.noRecursion.contains(next);if !k{return nil,false};if skip{return next,true}
 if next!=n{if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)}
 // Original recurseFunc({case _:Let=>Nil}).lift on new result.
 rec:=sourceoption.None[sourcewriterlist.List[Node]]()
 if _,k:=next.(*Let);k{rec=sourceoption.Some(sourcewriterlist.Nil[Node]())}
 var allowed scalachamp.Set[any]
 if rec.IsDefined(){
    ops,k:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},func(a,b any)(bool,bool){return false,true},func(a,b any)(bool,bool){return false,false});if !k{return nil,false}
    allowed,k=scalachamp.Empty(ops,scalachamp.SetFactory);if !k{return nil,false}
 }
 children,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
    if rec.IsDefined(){yes,k:=allowed.Contains(v);if !k||!yes{return v,k}};return s.slot(v,pair.context)
 });if !k{return nil,false}
 orig,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(orig,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 if same{return next,true}
 switch next.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:return sourcePIExpressionChanged(next,mapped)
 case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:return sourcePIFixedChanged(next,mapped)
 default:return nil,false
 }
}
func sourceSanitizerRewriteNode(n Node,c *sourceSanitizerContext)(Node,bool){
 if c==nil{return nil,false};s:=sourceNewSanitizerStrategy(c)
 s.changed=false
 r,k:=s.visit(n,s.defaultContext.Get());if !k{return nil,false}
 s.changed=r!=n;if s.changed{r.InitProperties()};return r,true
}
func sourceTerminationSanitize(e Exp,replacements scalachamp.Map[string,Exp],scope scalachamp.Set[string])(Exp,bool){
 c,k:=sourceSanitizerInitialContext(e,replacements,scope);if !k{return nil,false}
 r,k:=sourceSanitizerRewriteNode(e,c);if !k{return nil,false};v,k:=r.(Exp);return v,k
}
