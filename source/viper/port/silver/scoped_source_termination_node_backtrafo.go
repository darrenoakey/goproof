// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Ast.scala230–260 TransformableErrors.nodeTrafoStrat lazy,
// StrategyBuilder.Slim TopDown and RepeatedStrategy.scala605–615.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceBackTrafoContext struct{owner *sourceBackTrafoStrategy}
func(c *sourceBackTrafoContext)addAncestor(Node)*sourceBackTrafoContext{return c}
func(c *sourceBackTrafoContext)replaceNode(Node)*sourceBackTrafoContext{return c}
type sourceBackTrafoPair struct{node Node;context *sourceBackTrafoContext}
type sourceBackTrafoNoContext struct{_ byte}
func(*sourceBackTrafoNoContext)get(s *sourceBackTrafoStrategy)*sourceBackTrafoContext{return &sourceBackTrafoContext{s}}
type sourceBackTrafoStrategy struct{
 receiver Node
 mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourceBackTrafoContext]
 noRecursion *sourceRefuteNoRecursion
 active map[Node]bool
}
func sourceNewBackTrafoStrategy(receiver Node)*sourceBackTrafoStrategy{
 s:=&sourceBackTrafoStrategy{receiver:receiver,mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceBackTrafoContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 factory:=&sourceBackTrafoNoContext{}
 s.defaultContext=sourceoption.Some(factory.get(s));s.mode=Traverse.TopDown();return s
}
func sourceBackTrafoOption(e ErrorTrafo)(sourceoption.Option[ErrorNode],bool){
 no:=sourceoption.None[ErrorNode]()
 switch t:=e.(type){
 case *ErrTrafo:o,k:=sourceErrTrafoFields(t);if !k{return no,false};return o.nTransformations,true
 case *ReTrafo:o,k:=sourceReTrafoFields(t);if !k{return no,false};return o.nTransformations,true
 default:f,k:=sourceSelectedTrafoFields(e);if !k{return no,false};return f.node,true
 }
}
func(s *sourceBackTrafoStrategy)rule(n Node,c *sourceBackTrafoContext)(*sourceBackTrafoPair,bool){
 probe:=&sourceBackTrafoPair{n,c}
 if _,match:=probe.node.(TransformableErrors);!match{return &sourceBackTrafoPair{n,c},true}
 input:=&sourceBackTrafoPair{n,c}
 here,k:=input.node.(ErrorNode);if !k{return nil,false}
 // Original transformNode uses actual current node's errT and retained
 // nTransformations.getOrElse(by-name current node).
 opt,k:=sourceBackTrafoOption(here.ErrT());if !k{return nil,false}
 var out Node=here
 if opt.IsDefined(){out=opt.Get()}
 pair:=&sourceBackTrafoPair{out,input.context}
 return &sourceBackTrafoPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceBackTrafoList[A any](s *sourceBackTrafoStrategy,c *sourceBackTrafoContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourceBackTrafoVector[A any](s *sourceBackTrafoStrategy,c *sourceBackTrafoContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourceBackTrafoStrategy)slot(v any,c *sourceBackTrafoContext)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourceBackTrafoList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceBackTrafoVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceBackTrafoList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceBackTrafoVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceBackTrafoList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceBackTrafoVector(s,c,x)
 case sourcewriterlist.List[Stmt]:return sourceBackTrafoList(s,c,x)
 case sourcewriterlist.List[Declaration]:return sourceBackTrafoList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourceBackTrafoVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourceBackTrafoVector(s,c,x)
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
func(s *sourceBackTrafoStrategy)visit(n Node,c *sourceBackTrafoContext)(Node,bool){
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

func sourceBackTrafoLazy(receiver Node)(*sourceBackTrafoStrategy,bool){
 if !sourcePureFunctionNodeOwned(receiver){return nil,false}
 if _,k:=receiver.(TransformableErrors);!k{return nil,false}
 carrier,k:=receiver.(interface{sourceNodeBase()*NodeBase});if !k{return nil,false}
 b:=carrier.sourceNodeBase();if b==nil||b.Self()!=receiver{return nil,false}
 return b.sourceBackTrafo.GetQualified(func()(*sourceBackTrafoStrategy,bool){return sourceNewBackTrafoStrategy(receiver),true},func(s *sourceBackTrafoStrategy)bool{
    return s!=nil&&s.receiver==receiver&&s.mode==Traverse.TopDown()&&!s.force&&s.noRecursion!=nil&&s.defaultContext.Known()&&s.defaultContext.IsDefined()&&s.defaultContext.Get().owner==s
 })
}
func sourceBackTrafoRepeat(receiver Node,n ErrorNode)(ErrorNode,bool){
 s,k:=sourceBackTrafoLazy(receiver);if !k{return nil,false}
 execute:=func(n Node)(Node,bool){
   s.changed=false
   r,k:=s.visit(n,s.defaultContext.Get());if !k{return nil,false}
   s.changed=r!=n;if s.changed{r.InitProperties()};return r,true
 }
 result,k:=execute(n);if !k{return nil,false}
 j:=int32(1)
 for s.changed{
    result,k=execute(result);if !k{return nil,false}
    j++;if j>=10000{return nil,false} // original assertion exception held
 }
 v,k:=result.(ErrorNode);return v,k
}
