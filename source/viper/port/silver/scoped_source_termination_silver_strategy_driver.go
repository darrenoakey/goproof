// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala317–359 extractor ViperStrategy.Slim
// TopDown, Strategy.scala351–447 and Rewritable.withChildren.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceTerminationExtractContext struct{owner *sourceTerminationExtractStrategyOwner}
type sourceTerminationExtractFactory struct{_ byte}
func(*sourceTerminationExtractFactory)get(s *sourceTerminationExtractStrategyOwner)*sourceTerminationExtractContext{return &sourceTerminationExtractContext{s}}
type sourceTerminationExtractPair struct{node Node;context *sourceTerminationExtractContext}
type sourceTerminationExtractRule struct{owner *sourceTerminationExtractStrategyOwner}
type sourceTerminationExtractStrategyOwner struct{
 wrapper *SlimStrategy[Node];plugin *TerminationPlugin
 mode *rt.EnumValue;force bool;ruleOwner *sourceTerminationExtractRule
 defaultContext sourceoption.Option[*sourceTerminationExtractContext]
 noRecursion *sourceRefuteNoRecursion
 recurse func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool)
 active map[Node]bool
}
func sourceTerminationSilverAllowed(n Node)(sourceoption.Option[sourcewriterlist.List[any]],bool){
 no:=sourceoption.None[sourcewriterlist.List[any]]()
 switch x:=n.(type){
 case *Program:
   f,k:=ScopedSourceProgramFieldsOf(x);if !k{return no,false}
   return sourceoption.Some(sourcewriterlist.Literal[any](f.Functions,f.Methods)),true
 case *Method:
   f,k:=sourceProgramMethodCallFields(x);if !k{return no,false}
   return sourceoption.Some(sourcewriterlist.Literal[any](f.body)),true
 }
 return no,true
}
func sourceNewTerminationExtractStrategy(p *TerminationPlugin)*SlimStrategy[Node]{
 // Original SlimStrategy initial state TopDown, default context None,
 // noRecursion empty, rule selected below; defaultContext then RecurseFunc.
 wrapper:=&SlimStrategy[Node]{};wrapper.InitSelf(wrapper)
 mode:=Traverse.TopDown();wrapper.traversionMode=mode
 owner:=&sourceTerminationExtractStrategyOwner{wrapper:wrapper,plugin:p,mode:mode,force:false,defaultContext:sourceoption.None[*sourceTerminationExtractContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 owner.ruleOwner=&sourceTerminationExtractRule{owner}
 factory:=&sourceTerminationExtractFactory{}
 owner.defaultContext=sourceoption.Some(factory.get(owner))
 owner.recurse=sourceTerminationSilverAllowed
 wrapper.sourceTerminationExtract=owner
 return wrapper
}
func sourceTerminationExtractStrategy(p *TerminationPlugin)(*sourceTerminationExtractStrategyOwner,bool){
 if _,k:=sourceDefaultPluginFields(p);!k{return nil,false}
 wrapper,k:=p.extractDecreases.GetQualified(func()(Strategy[Node,SimpleContext[Node]],bool){return sourceNewTerminationExtractStrategy(p),true},func(v Strategy[Node,SimpleContext[Node]])bool{
   concrete,k:=v.(*SlimStrategy[Node]);if !k||concrete==nil||concrete.sourceTerminationExtract==nil{return false}
   o:=concrete.sourceTerminationExtract
   return o.wrapper==concrete&&o.plugin==p&&o.mode==Traverse.TopDown()&&concrete.traversionMode==o.mode&&!o.force&&!concrete.shouldForceCopy&&o.ruleOwner!=nil&&o.ruleOwner.owner==o&&o.defaultContext.Known()&&o.defaultContext.IsDefined()&&o.defaultContext.Get().owner==o&&o.noRecursion!=nil&&o.recurse!=nil
 });if !k{return nil,false}
 return wrapper.(*SlimStrategy[Node]).sourceTerminationExtract,true
}
func(s *sourceTerminationExtractStrategyOwner)rule(n Node,c *sourceTerminationExtractContext,format sourceDecreasesCommentString)(*sourceTerminationExtractPair,bool){
 if c==nil||c.owner!=s||s.ruleOwner==nil||s.ruleOwner.owner!=s{return nil,false}
 probe:=&sourceTerminationExtractPair{n,c}
 switch probe.node.(type){case *Function,*Method,*While:default:return &sourceTerminationExtractPair{n,c},true}
 input:=&sourceTerminationExtractPair{n,c}
 var result Node;var k bool
 switch x:=input.node.(type){
 case *Function:result,k=sourceTerminationExtractFunction(s.plugin,x,format)
 case *Method:result,k=sourceTerminationExtractMethod(s.plugin,x,format)
 case *While:result,k=sourceTerminationExtractWhile(s.plugin,x,format)
 }
 if !k{return nil,false}
 // Original source rule result and SimpleContext.replaceNode identity.
 pair:=&sourceTerminationExtractPair{result,input.context}
 return &sourceTerminationExtractPair{pair.node,pair.context},true
}
func sourceTerminationRewriteList[A any](s *sourceTerminationExtractStrategyOwner,c *sourceTerminationExtractContext,v sourcewriterlist.List[A],format sourceDecreasesCommentString)(any,bool){
 return sourcewriterlist.MapQualified(v,func(n A)(A,bool){
   var no A;node,ok:=any(n).(Node);if !ok{return no,false};next,k:=s.visit(node,c,format);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(next)
 })
}
func sourceTerminationRewriteVector[A Node](s *sourceTerminationExtractStrategyOwner,c *sourceTerminationExtractContext,v sourcewritervec.SourceWriterEffectVector[A],format sourceDecreasesCommentString)(any,bool){
 return sourcewritervec.Map(v,func(n A)(A,bool){
   var no A;next,k:=s.visit(n,c,format);if !k{return no,false};r,k:=next.(A);return r,k&&sourcePureFunctionNodeOwned(r)
 })
}
func(s *sourceTerminationExtractStrategyOwner)rewriteSlot(v any,c *sourceTerminationExtractContext,format sourceDecreasesCommentString)(any,bool){
 if n,ok:=v.(Node);ok{return s.visit(n,c,format)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[*Domain]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[*Field]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[*Function]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[*Predicate]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[*Method]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[ExtensionMember]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[Declaration]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[Exp]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewriterlist.List[Stmt]:return sourceTerminationRewriteList(s,c,x,format)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceTerminationRewriteVector(s,c,x,format)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceTerminationRewriteVector(s,c,x,format)
 case sourceoption.Option[Exp]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   result,k:=s.visit(x.Get(),c,format);if !k{return nil,false};e,k:=result.(Exp);if !k{return nil,false};return sourceoption.Some(e),true
 case sourceoption.Option[*Seqn]:
   if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
   result,k:=s.visit(x.Get(),c,format);if !k{return nil,false};body,k:=result.(*Seqn);if !k{return nil,false};return sourceoption.Some(body),true
 case string:return x,true
 }
 return nil,false
}
func(s *sourceTerminationExtractStrategyOwner)visit(n Node,c *sourceTerminationExtractContext,format sourceDecreasesCommentString)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 pair,k:=s.rule(n,c,format);if !k{return nil,false};next:=pair.node
 skip,k=s.noRecursion.contains(next);if !k{return nil,false};if skip{return next,true}
 if next!=n{if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)}
 rec,k:=s.recurse(next);if !k||!rec.Known(){return nil,false}
 var allowed scalachamp.Set[any]
 if rec.IsDefined(){
  ops,k:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))},sourceTerminationSilverSlotIdentity);if !k{return nil,false}
  builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return nil,false}
  if !sourcewriterlist.Forall(rec.Get(),builder.Add){return nil,false};allowed=builder.Result()
 }
 children,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
   if rec.IsDefined(){yes,k:=allowed.Contains(v);if !k{return nil,false};if !yes{return v,true}}
   return s.rewriteSlot(v,pair.context,format)
 });if !k{return nil,false}
 original,k:=sourceTerminationPrimaryChildren(next);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(original,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 if same{return next,true}
 return sourceTerminationChangedConstructor(next,mapped)
}
func sourceTerminationExtractProgram(p *TerminationPlugin,input *Program,format sourceDecreasesCommentString)(*Program,bool){
 if format==nil{return nil,false}
 s,k:=sourceTerminationExtractStrategy(p);if !k{return nil,false}
 s.wrapper.changed=false
 node,k:=s.visit(input,s.defaultContext.Get(),format);if !k{return nil,false}
 s.wrapper.changed=node!=input
 if s.wrapper.changed{node.InitProperties()}
 result,k:=node.(*Program);return result,k
}
