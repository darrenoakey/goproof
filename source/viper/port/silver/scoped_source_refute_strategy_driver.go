// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original ViperStrategy.Slim default TopDown, Rule, Method body-only
// recurseFunc and Refute beforeVerify actual source method List.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceRefuteSlimContext struct{strategy *sourceRefuteSlim}
type sourceRefuteSlimPair struct{node Node;context *sourceRefuteSlimContext}
type sourceRefuteNoRecursion struct{_ byte}
func(x *sourceRefuteNoRecursion)contains(any)(bool,bool){return false,x!=nil}
type sourceRefuteNoContext struct{_ byte}
func(*sourceRefuteNoContext)get(s *sourceRefuteSlim)*sourceRefuteSlimContext{return &sourceRefuteSlimContext{s}}
type sourceRefuteSlim struct{
 count int32
 context sourceoption.Option[*sourceRefuteSlimContext]
 noRecursion *sourceRefuteNoRecursion
 active map[Node]bool
 changed bool
}
func sourceNewRefuteSlim()*sourceRefuteSlim{
 s:=&sourceRefuteSlim{context:sourceoption.None[*sourceRefuteSlimContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 factory:=&sourceRefuteNoContext{}
 s.context=sourceoption.Some(factory.get(s))
 return s
}
func(s *sourceRefuteSlim)executeRule(n Node,c *sourceRefuteSlimContext)(*sourceRefuteSlimPair,bool){
 if c==nil||c.strategy!=s{return nil,false}
 // Original Rule.isDefinedAt fresh pair then separate apply pair.
 probe:=&sourceRefuteSlimPair{n,c}
 if _,defined:=probe.node.(*Refute);!defined{return &sourceRefuteSlimPair{n,c},true}
 input:=&sourceRefuteSlimPair{n,c}
 r:=input.node.(*Refute)
 next,known:=sourceRefuteRuleReplacement(r,&s.count);if !known{return nil,false}
 pair:=&sourceRefuteSlimPair{next,input.context}
 // Actual SimpleContext.replaceNode same c. Original TopDown driver
 // contains no automatic preserveMetaData call at this site.
 return &sourceRefuteSlimPair{pair.node,pair.context},true
}
func sourceRefuteMethodAllowed(n Node)(sourceoption.Option[sourcewriterlist.List[any]],bool){
 if m,ok:=n.(*Method);ok{
  o,known:=sourceParsedMethodFields(m);if !known||o.partial{return sourceoption.None[sourcewriterlist.List[any]](),false}
  return sourceoption.Some(sourcewriterlist.Literal[any](o.fields.Body)),true
 }
 return sourceoption.None[sourcewriterlist.List[any]](),true
}
func sourceRefuteMembershipEqual(a,b any)(bool,bool){
 x,xok:=a.(sourceoption.Option[*Seqn]);y,yok:=b.(sourceoption.Option[*Seqn])
 if !xok||!yok{return false,true}
 return sourceMethodBodyEqual(x,y,func(a,b Node)(bool,bool){return sourceRefuteNodeEqual(a,b,make(map[sourceParsedNodePair]bool))})
}
func sourceRefuteMembershipSame(a,b any)(bool,bool){
 x,xok:=a.(sourceoption.Option[*Seqn]);y,yok:=b.(sourceoption.Option[*Seqn])
 if !xok||!yok{return false,true}
 if !x.Known()||!y.Known(){return false,false}
 return sourceoption.Same(x,y),true
}
func sourceRefuteRewriteList[A any](s *sourceRefuteSlim,c *sourceRefuteSlimContext,list sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(list,func(a A)(A,bool){
  var no A
  node,ok:=any(a).(Node);if !ok{return no,false}
  v,known:=s.visit(node,c);if !known{return no,false}
  result,ok:=v.(A);return result,ok&&sourcePureFunctionNodeOwned(v)
 })
}
func(s *sourceRefuteSlim)rewriteSlot(v any,c *sourceRefuteSlimContext)(any,bool){
 if n,ok:=v.(Node);ok{return s.visit(n,c)}
 excluded,known:=s.noRecursion.contains(v);if !known{return nil,false};if excluded{return v,true}
 switch x:=v.(type){
 case sourceoption.Option[*Seqn]:
  if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
  next,known:=s.visit(x.Get(),c);if !known{return nil,false}
  seqn,ok:=next.(*Seqn);if !ok{return nil,false};return sourceoption.Some(seqn),true
 case sourcewriterlist.List[Stmt]:return sourceRefuteRewriteList(s,c,x)
 case sourcewriterlist.List[Declaration]:return sourceRefuteRewriteList(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceRefuteRewriteList(s,c,x)
 case sourcewriterlist.List[Exp]:return sourceRefuteRewriteList(s,c,x)
 case string:return x,true
 }
 return nil,false
}
func(s *sourceRefuteSlim)visit(n Node,c *sourceRefuteSlimContext)(Node,bool){
 if s==nil||s.noRecursion==nil||!sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
 if _,known:=sourceRefuteStrategySlots(n);!known{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 excluded,known:=s.noRecursion.contains(n);if !known{return nil,false};if excluded{return n,true}
 pair,known:=s.executeRule(n,c);if !known{return nil,false}
 next:=pair.node
 excluded,known=s.noRecursion.contains(next);if !known{return nil,false};if excluded{return next,true}
 if next!=n{if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)}
 // Original recurseFunc.lift.fold default true or selected Set.
 rec,known:=sourceRefuteMethodAllowed(next);if !known{return nil,false}
 var allowed scalachamp.Set[any]
 if rec.IsDefined(){
  ops,known:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},sourceRefuteMembershipEqual,sourceRefuteMembershipSame);if !known{return nil,false}
  builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return nil,false}
  for rem:=rec.Get();!rem.IsEmpty();rem=sourcewriterlist.DropOne(rem){if !builder.Add(sourcewriterlist.Head(rem)){return nil,false}}
  allowed=builder.Result()
 }
 children,known:=sourceRefuteStrategyChildren(next);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
  if rec.IsDefined(){yes,known:=allowed.Contains(v);if !known{return nil,false};if !yes{return v,true}}
  return s.rewriteSlot(v,pair.context)
 });if !known{return nil,false}
 original,known:=sourceRefuteStrategyChildren(next);if !known{return nil,false}
 same,known:=sourcewriterlist.Equal(original,mapped,func(a,b any)(bool,bool){return sourceRefuteStrategySlotEqual(a,b,make(map[sourceParsedNodePair]bool))})
 if !known{return nil,false};if same{return next,true}
 return sourceRefuteChangedConstructor(next,mapped)
}
func(s *sourceRefuteSlim)execute(n Node)(Node,bool){
 if s==nil||!s.context.Known()||s.context.IsEmpty(){return nil,false}
 s.changed=false
 result,known:=s.visit(n,s.context.Get());if !known{return nil,false}
 s.changed=result!=n
 if s.changed{result.InitProperties()} // original Rewritable default no-op for Silver
 return result,true
}
func sourceRefuteBeforeVerify(x *RefutePlugin,input *Program)(*Program,bool){
 if _,known:=sourceDefaultPluginFields(x);!known{return nil,false}
 f,known:=ScopedSourceProgramFieldsOf(input);if !known{return nil,false}
 methods,known:=sourcewriterlist.MapQualified(f.Methods,func(m *Method)(*Method,bool){
  strategy:=sourceNewRefuteSlim() // original independent per-method counter/Strategy
  next,known:=strategy.execute(m);if !known{return nil,false}
  result,ok:=next.(*Method);return result,ok
 });if !known{return nil,false}
 // Original independent Program primary getter order and metadata,
 // unchanged other source collection owners even when methods same.
 return NewScopedSourceProgram(ScopedSourceProgramFields{Domains:f.Domains,Fields:f.Fields,Functions:f.Functions,Predicates:f.Predicates,Methods:methods,Extensions:f.Extensions},input.Pos(),input.Info(),input.ErrT())
}
