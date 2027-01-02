// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala200–222 actual CustomContext TopDown.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourcePureBoolContext struct{c sourceTerminationExpressionContext;owner *sourcePureBoolStrategy}
func(c *sourcePureBoolContext)addAncestor(Node)*sourcePureBoolContext{return c}
func(c *sourcePureBoolContext)replaceNode(Node)*sourcePureBoolContext{return c}
func(c *sourcePureBoolContext)updateContext(v sourceTerminationExpressionContext)*sourcePureBoolContext{return &sourcePureBoolContext{v,c.owner}}
type sourcePureBoolContextPair struct{node Node;context *sourcePureBoolContext}
type sourcePureBoolPartialContext struct{initial sourceTerminationExpressionContext}
func(p *sourcePureBoolPartialContext)get(s *sourcePureBoolStrategy)*sourcePureBoolContext{return &sourcePureBoolContext{p.initial,s}}
type sourcePureBoolStrategy struct{
 owner *sourceExpTransformerOwner; mode *rt.EnumValue
 force,changed bool; defaultContext sourceoption.Option[*sourcePureBoolContext]
 noRecursion *sourceRefuteNoRecursion
 recurse *sourceExpPureRecursionPF
 active map[Node]bool
}
func sourceNewPureBoolStrategy(b *ExpTransformerBase,c sourceTerminationExpressionContext)(*sourcePureBoolStrategy,bool){
 o,k:=sourceExpTransformerFields(b);if !k||c==nil{return nil,false}
 // Original ViperStrategy.CustomContext constructor, wrapped rule,
 // defaultContext(new PartialContextCC(initial)), then traverse and recurseFunc.
 s:=&sourcePureBoolStrategy{owner:o,mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourcePureBoolContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 factory:=&sourcePureBoolPartialContext{c}
 s.defaultContext=sourceoption.Some(factory.get(s));s.mode=Traverse.TopDown();s.recurse=o.recurse
 return s,true
}
func(s *sourcePureBoolStrategy)rule(n Node,c *sourcePureBoolContext)(*sourcePureBoolContextPair,bool){
 if c==nil||c.owner!=s||s.owner==nil{return nil,false}
 // Rule.execute outer PF probe then independent wrapper application,
 // wrapper guarded case repeats its inner p.isDefinedAt.
 outerProbe:=&sourcePureBoolContextPair{n,c}
 innerProbe:=&sourceExpPurePair{outerProbe.node,outerProbe.context.c}
 matched,k:=s.owner.rewrite.defined(innerProbe);if !k{return nil,false}
 if !matched{return &sourcePureBoolContextPair{n,c},true}
 outerInput:=&sourcePureBoolContextPair{n,c}
 guard:=&sourceExpPurePair{outerInput.node,outerInput.context.c}
 matched,k=s.owner.rewrite.defined(guard);if !k||!matched{return nil,false}
 innerInput:=&sourceExpPurePair{outerInput.node,outerInput.context.c}
 innerResult,k:=s.owner.rewrite.apply(innerInput);if !k||innerResult==nil{return nil,false}
 wrapperResult:=&sourcePureBoolContextPair{innerResult.node,c.updateContext(innerResult.context)}
 return &sourcePureBoolContextPair{wrapperResult.node,wrapperResult.context.replaceNode(wrapperResult.node)},true
}
func sourcePureBoolList[A any](s *sourcePureBoolStrategy,c *sourcePureBoolContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourcePureBoolVector[A any](s *sourcePureBoolStrategy,c *sourcePureBoolContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourcePureBoolStrategy)slot(v any,c *sourcePureBoolContext)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourcePureBoolList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourcePureBoolVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourcePureBoolList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourcePureBoolVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourcePureBoolList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourcePureBoolVector(s,c,x)
 case sourceoption.Option[Exp]:
    if !x.Known(){return nil,false};if x.IsEmpty(){return x,true};r,k:=s.visit(x.Get(),c);if !k{return nil,false};e,k:=r.(Exp);if !k{return nil,false};return sourceoption.Some(e),true
 case *sourceTerminationTypeListMap:return sourceTerminationListMapRewrite(x,s.noRecursion.contains,func(n Node)(Node,bool){return s.visit(n,c)})
 case ScopedSourceDomainTypeMap0:if !x.known(){return nil,false};return ScopedSourceDomainEmptyTypeMap(),true
 case string,bool:return x,true
 default:return nil,false
 }
}
func(s *sourcePureBoolStrategy)visit(n Node,c *sourcePureBoolContext)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false};s.active[n]=true;defer delete(s.active,n)
 pair,k:=s.rule(n,c.addAncestor(n));if !k{return nil,false};next:=pair.node
 skip,k=s.noRecursion.contains(next);if !k{return nil,false};if skip{return next,true}
 if next!=n{if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)}
 rec,k:=s.recurse.lift(next);if !k||!rec.Known(){return nil,false}
 var allowed scalachamp.Set[any]
 if rec.IsDefined(){
    // Original selected recursion result Nil or singleton. Actual
    // compact Set[Node] erased membership; no hash demanded.
    ops,k:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))},sourceTerminationSilverSlotIdentity);if !k{return nil,false}
    builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return nil,false}
    if !sourcewriterlist.Forall(rec.Get(),func(n Node)bool{return builder.Add(n)}){return nil,false};allowed=builder.Result()
 }
 children,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
    if rec.IsDefined(){yes,k:=allowed.Contains(v);if !k||!yes{return v,k}}
    return s.slot(v,pair.context)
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
func sourceTerminationPureBoolean(b *ExpTransformerBase,c sourceTerminationExpressionContext,e Exp)(Exp,bool){
 s,k:=sourceNewPureBoolStrategy(b,c);if !k{return nil,false}
 s.changed=false
 n,k:=s.visit(e,s.defaultContext.Get());if !k{return nil,false};s.changed=n!=e
 if s.changed{n.InitProperties()};result,k:=n.(Exp);return result,k
}
