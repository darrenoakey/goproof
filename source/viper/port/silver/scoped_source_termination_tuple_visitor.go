// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala399–414 and Strategy.scala187/943–1015.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationTupleContext struct{owner *sourceTerminationTupleVisitor}
type sourceTerminationTupleRuleInput struct{node Node;context *sourceTerminationTupleContext}
type sourceTerminationTupleContextFactory struct{_ byte}
func(*sourceTerminationTupleContextFactory)get(s *sourceTerminationTupleVisitor)*sourceTerminationTupleContext{return &sourceTerminationTupleContext{s}}
type sourceTerminationTupleVisitor struct{
 wrapper *StrategyVisitor[Node,SimpleContext[Node]]
 plugin *TerminationPlugin
 defaultContext sourceoption.Option[*sourceTerminationTupleContext]
 noRecursion *sourceRefuteNoRecursion
 recurse func(Node)(sourceoption.Option[sourcewriterlist.List[Node]],bool)
 active map[Node]bool
}
func sourceTerminationTupleRecurse(n Node)(sourceoption.Option[sourcewriterlist.List[Node]],bool){
 switch x:=n.(type){
 case *CondExp:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Thn(),x.Els())),true
 case *Applying:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Body())),true
 case *Unfolding:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Body())),true
 case *CurrentPerm:return sourceoption.Some(sourcewriterlist.Nil[Node]()),true
 default:return sourceoption.None[sourcewriterlist.List[Node]](),true
 }
}
func sourceNewTerminationTupleVisitor(p *TerminationPlugin)*StrategyVisitor[Node,SimpleContext[Node]]{
 // Original StrategyVisitor constructor before defaultContext factory
 // and independent recurseFunc assignment.
 wrapper:=&StrategyVisitor[Node,SimpleContext[Node]]{};wrapper.InitSelf(wrapper)
 owner:=&sourceTerminationTupleVisitor{wrapper:wrapper,plugin:p,defaultContext:sourceoption.None[*sourceTerminationTupleContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 factory:=&sourceTerminationTupleContextFactory{}
 owner.defaultContext=sourceoption.Some(factory.get(owner))
 owner.recurse=sourceTerminationTupleRecurse
 wrapper.sourceTerminationTuple=owner
 return wrapper
}
func sourceTerminationTupleStrategy(p *TerminationPlugin)(*StrategyVisitor[Node,SimpleContext[Node]],bool){
 if _,k:=sourceDefaultPluginFields(p);!k{return nil,false}
 return p.checkDecreasesTup.GetQualified(func()(*StrategyVisitor[Node,SimpleContext[Node]],bool){return sourceNewTerminationTupleVisitor(p),true},func(v *StrategyVisitor[Node,SimpleContext[Node]])bool{
   if v==nil||v.sourceTerminationTuple==nil{return false}
   o:=v.sourceTerminationTuple
   return o.wrapper==v&&o.plugin==p&&o.defaultContext.Known()&&o.defaultContext.IsDefined()&&o.defaultContext.Get().owner==o&&o.noRecursion!=nil&&o.recurse!=nil
 })
}
func(s *sourceTerminationTupleVisitor)visitSlot(v any,c *sourceTerminationTupleContext)bool{
 if n,ok:=v.(Node);ok{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return false};if skip{return true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:_,k:=sourcewriterlist.MapQualified(x,func(e Exp)(struct{},bool){return struct{}{},s.visit(e,c)});return k
 case sourcewritervec.SourceWriterEffectVector[Exp]:_,k:=sourcewritervec.Map(x,func(e Exp)(struct{},bool){return struct{}{},s.visit(e,c)});return k
 case string:return true
 default:return false
 }
}
func(s *sourceTerminationTupleVisitor)rule(input *sourceTerminationTupleRuleInput)bool{
 if input==nil||input.context==nil||input.context.owner!=s{return false}
 switch x:=input.node.(type){
 case *MagicWand:
   e,k:=sourceNewConsistencyError("Magic wand expressions are not allowed as termination measure.",x.Pos());if !k||!sourceTerminationReportConsistency(s.plugin,e){return false}
 case *InhaleExhaleExp:
   e,k:=sourceNewConsistencyError("Inhale Exhale expressions are not allowed as termination measure.",x.Pos());if !k||!sourceTerminationReportConsistency(s.plugin,e){return false}
 }
 return true
}
func(s *sourceTerminationTupleVisitor)visit(n Node,c *sourceTerminationTupleContext)bool{
 skip,k:=s.noRecursion.contains(n);if !k{return false};if skip{return true}
 if c==nil||c.owner!=s||!sourcePureFunctionNodeOwned(n)||s.active[n]{return false}
 s.active[n]=true;defer delete(s.active,n)
 // Original NoContext.addAncestor identity; total SlimVisitor PF
 // wrapper probe and apply once before recursionFunc.lift.
 probe:=&sourceTerminationTupleRuleInput{n,c}
 defined:=probe.node!=nil&&probe.context!=nil // total source wrapper for admitted N
 if defined{input:=&sourceTerminationTupleRuleInput{n,c};if !s.rule(input){return false}}
 allowed,k:=s.recurse(n);if !k||!allowed.Known(){return false}
 var set scalachamp.Set[Node]
 if allowed.IsDefined(){
   ops,k:=scalachamp.NewOps(func(n Node)(uint32,bool){return ScopedSourceFunctionChildHash(n)},func(a,b Node)(bool,bool){return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},func(a,b Node)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)})
   if !k{return false};builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return false}
   if !sourcewriterlist.Forall(allowed.Get(),builder.Add){return false};set=builder.Result()
 }
 children,k:=sourceRefuteStrategyChildren(n);if !k{return false}
 // Original complete children.filter before foreach visit.
 filtered,k:=sourcewriterlist.FilterQualified(children,func(v any)(bool,bool){
    if allowed.IsEmpty(){return true,true}
    node,ok:=v.(Node);if !ok{return false,false}
    return set.Contains(node)
 });if !k{return false}
 return sourcewriterlist.Forall(filtered,func(v any)bool{return s.visitSlot(v,c)})
}
func sourceTerminationTupleExecute(p *TerminationPlugin,e Exp)bool{
 wrapper,k:=sourceTerminationTupleStrategy(p);if !k{return false}
 s:=wrapper.sourceTerminationTuple
 return s.visit(e,s.defaultContext.Get())
}
