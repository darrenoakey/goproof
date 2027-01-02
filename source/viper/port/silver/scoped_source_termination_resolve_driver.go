// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala75–114 and Strategy.scala112,
// 226–237,373–447,1121–1136 selected TopDown unchanged source root.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourcePNodeSlimRule struct{
 defined func(PNode)(bool,bool)
 apply func(PNode)(PNode,bool)
}
type sourcePNodeSlimContext struct{strategy *sourcePNodeSlim}
type sourcePNodeSlimPair struct{node PNode;context *sourcePNodeSlimContext}
type sourcePNodeNoContext struct{_ byte}
func(*sourcePNodeNoContext)get(s *sourcePNodeSlim)*sourcePNodeSlimContext{return &sourcePNodeSlimContext{s}}
// Selected original fresh noRecursion ListBuffer remains empty.
// Physical mutable ListBuffer backing is held; no value hash/equality
// or NodeEq callback is demanded by contains on this known empty state.
type sourcePNodeEmptyNoRecursion struct{_ byte}
func(b *sourcePNodeEmptyNoRecursion)contains(any)(bool,bool){return false,b!=nil}
type sourcePNodeSlim struct{
 rule *sourcePNodeSlimRule
 noRecursion *sourcePNodeEmptyNoRecursion
 context sourceoption.Option[*sourcePNodeSlimContext]
 recurse func(PNode)(sourcewriterlist.List[any],bool,bool)
 active map[PNode]bool
 changed bool
}
func newSourcePNodeSlim(defined func(PNode)(bool,bool),apply func(PNode)(PNode,bool),recurse func(PNode)(sourcewriterlist.List[any],bool,bool))*sourcePNodeSlim{
 s:=&sourcePNodeSlim{noRecursion:&sourcePNodeEmptyNoRecursion{},context:sourceoption.None[*sourcePNodeSlimContext](),rule:&sourcePNodeSlimRule{defined,apply},active:make(map[PNode]bool)}
 // Original StrategyBuilder.Slim defaultContext new NoContext, then
 // traverse TopDown; actual recurseFunc setter follows construction.
 factory:=&sourcePNodeNoContext{}
 s.context=sourceoption.Some(factory.get(s))
 s.recurse=recurse
 return s
}
func(s *sourcePNodeSlim)ruleExecute(n PNode,c *sourcePNodeSlimContext)(*sourcePNodeSlimPair,bool){
 if c==nil||c.strategy!=s||s.rule==nil||s.rule.defined==nil||s.rule.apply==nil{return nil,false}
 probe:=&sourcePNodeSlimPair{n,c}
 defined,known:=s.rule.defined(probe.node);if !known{return nil,false}
 if !defined{return &sourcePNodeSlimPair{n,c},true}
 input:=&sourcePNodeSlimPair{n,c}
 result,known:=s.rule.apply(input.node);if !known||!sourcePNodeOwned(result){return nil,false}
 pair:=&sourcePNodeSlimPair{result,input.context}
 // SimpleContext.replaceNode returns same context.
 return &sourcePNodeSlimPair{pair.node,pair.context},true
}
func(s *sourcePNodeSlim)visit(n PNode,c *sourcePNodeSlimContext)(PNode,bool){
 if s==nil||s.noRecursion==nil||s.recurse==nil||!sourcePNodeOwned(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 excluded,known:=s.noRecursion.contains(n);if !known{return nil,false};if excluded{return n,true}
 // Original noRecursion.contains on actual default empty buffer,
 // context.addAncestor retains same SimpleContext then Rule.execute.
 pair,known:=s.ruleExecute(n,c);if !known{return nil,false};next:=pair.node
 excluded,known=s.noRecursion.contains(next);if !known{return nil,false};if excluded{return next,true}
 // Original TopDown always visits the result, even changed PF output.
 // Admit exact selected transformed PredicateInstance or DecreasesTuple;
 // broader changed rule classes and product construction remain held.
 if next!=n{
  switch changed:=next.(type){
  case *PPredicateInstance:if _,known:=sourcePPredicateInstanceFields(changed);!known{return nil,false}
  case *PDecreasesTuple:if _,known:=sourcePDecreasesFields(changed);!known{return nil,false}
  default:return nil,false
  }
 }
 rec,matched,known:=s.recurse(next);if !known{return nil,false}
 lifted:=sourceoption.None[sourcewriterlist.List[any]]()
 if matched{if !rec.Known(){return nil,false};lifted=sourceoption.Some(rec)}
 switch q:=next.(type){
 case *PProgram:
  // Original lift None.fold default allow-all predicate, actual
  // children.map and independent withChildren same-root equality.
  if lifted.IsDefined(){return nil,false}
  return sourceRewritePProgramUnchanged(q,s.noRecursion.contains,func(child PNode)(PNode,bool){return s.visit(child,pair.context)},func(a,b PNode)(bool,bool){
   return sourceTerminationRootProductEqual(a,b,make(map[[2]*PProgram]bool))
  })
 case *PFunction:
  return sourceTerminationRewriteCallableUnchanged(q,lifted,func(v any)(any,bool){return s.rewriteTerminationSlot(v,pair.context)})
 case *PMethod:
  return sourceTerminationRewriteCallableUnchanged(q,lifted,func(v any)(any,bool){return s.rewriteTerminationSlot(v,pair.context)})
 case PMember:
  // Selected nonextension PMember recursor yields actual Nil.
  if lifted.IsEmpty()||!lifted.Get().IsEmpty(){return nil,false}
  return sourceRewriteSkippedPMember(q,lifted)
 }
 // Original selected unmatched recursor None.fold allow-all for
 // admitted primary products (specs/delimited/decreases and literals).
 if lifted.IsDefined(){return nil,false}
 return sourceTerminationRewriteSelectedUnchanged(s,next,pair.context)
}
func(s *sourcePNodeSlim)execute(n PNode)(PNode,bool){
 if s==nil||!s.context.Known()||s.context.IsEmpty(){return nil,false}
 s.changed=false
 next,known:=s.visit(n,s.context.Get());if !known{return nil,false}
 s.changed=next!=n
 if s.changed{if !sourcePNodeInitProperties(next){return nil,false}}
 return next,true
}
func sourceTerminationBeforeResolve(x *TerminationPlugin,input *PProgram)(*PProgram,bool){
 if _,known:=sourceDefaultPluginFields(x);!known{return nil,false}
 if _,known:=sourcePProgramFields(input);!known{return nil,false}
 // Actual original both rule PFs have final catchall and therefore
 // isDefinedAt is true for selected valid source PNode.
 defined:=func(n PNode)(bool,bool){return true,sourcePNodeOwned(n)}
 transformPredicateInstances:=newSourcePNodeSlim(defined,func(n PNode)(PNode,bool){return sourceTerminationPredicateRule(input,n)},sourceTerminationPredicateRecurse)
 outer:=newSourcePNodeSlim(defined,func(n PNode)(PNode,bool){
  return sourceTerminationResolveRule(x,n,func(d *PDecreasesTuple)(*PDecreasesTuple,bool){
   next,known:=transformPredicateInstances.execute(d);if !known{return nil,false};v,ok:=next.(*PDecreasesTuple);return v,ok
  })
 },sourceTerminationResolveRecurse)
 result,known:=outer.execute(input);if !known{return nil,false}
 p,ok:=result.(*PProgram);return p,ok
}
