// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala55–143 ViperStrategy.Context BottomUp.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceMethodStrategyContext struct{ancestors sourcewriterlist.List[Node];c *MContext;owner *sourceMethodStrategy}
func(c *sourceMethodStrategyContext)addAncestor(n Node)*sourceMethodStrategyContext{return &sourceMethodStrategyContext{sourcewriterlist.Concat(c.ancestors,sourcewriterlist.Literal(n)),c.c,c.owner}}
func(c *sourceMethodStrategyContext)replaceNode(n Node)*sourceMethodStrategyContext{return &sourceMethodStrategyContext{sourcewriterlist.Concat(sourcewriterlist.DropRightOne(c.ancestors),sourcewriterlist.Literal(n)),c.c,c.owner}}
type sourceMethodStrategyPair struct{node Node;context *sourceMethodStrategyContext}
type sourceMethodStrategyPartialContext struct{c *MContext;ancestors sourcewriterlist.List[Node]}
func(p *sourceMethodStrategyPartialContext)get(s *sourceMethodStrategy)*sourceMethodStrategyContext{return &sourceMethodStrategyContext{p.ancestors,p.c,s}}
type sourceMethodStrategy struct{
 base *MethodCheckBase;mode *rt.EnumValue;force,changed bool
 defaultContext sourceoption.Option[*sourceMethodStrategyContext]
 noRecursion *sourceRefuteNoRecursion
 recurse func(Node)sourceoption.Option[sourcewriterlist.List[Node]]
 active map[Node]bool
}
func sourceNewMethodStrategy(b *MethodCheckBase,c *MContext)*sourceMethodStrategy{
 s:=&sourceMethodStrategy{base:b,mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceMethodStrategyContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
 p:=&sourceMethodStrategyPartialContext{c,sourcewriterlist.Nil[Node]()}
 s.defaultContext=sourceoption.Some(p.get(s));s.mode=Traverse.BottomUp()
 // Original .recurseFunc(avoidExpressions) installed after Context.
 s.recurse=func(n Node)sourceoption.Option[sourcewriterlist.List[Node]]{
    if _,k:=n.(Exp);k{return sourceoption.Some(sourcewriterlist.Nil[Node]())}
    return sourceoption.None[sourcewriterlist.List[Node]]()
 }
 return s
}
func(s *sourceMethodStrategy)recursiveGuard(call *MethodCall,c *sourceMethodStrategyContext)(bool,bool){
 o,k:=sourceMethodContextFields(c.c);if !k||o.outer!=s.base{return false,false}
 // Original ctxt.c.mutuallyRecursiveMeths receiver before program
 // lookup, then actual Set.contains of concrete Method.
 set:=o.recursive
 callee,k:=sourceMethodCallCallee(s.base,call);if !k{return false,false}
 return set.Contains(callee)
}
func(s *sourceMethodStrategy)rule(n Node,c *sourceMethodStrategyContext)(*sourceMethodStrategyPair,bool){
 if c==nil||c.owner!=s{return nil,false}
 probe:=&sourceMethodStrategyPair{n,c}
 switch x:=probe.node.(type){
 case *MethodCall:
    // PF.isDefinedAt first guarded case, then unguarded MethodCall.
    if _,k:=s.recursiveGuard(x,probe.context);!k{return nil,false}
 case *While:
 default:return &sourceMethodStrategyPair{n,c},true
 }
 input:=&sourceMethodStrategyPair{n,c}
 var out Stmt
 var k bool
 switch x:=input.node.(type){
 case *MethodCall:
    recursive,known:=s.recursiveGuard(x,input.context);if !known{return nil,false}
    out,k=sourceMethodCallCheck(s.base,x,input.context.c.MethodName(),recursive)
 case *While:out,k=sourceMethodWhileRule(s.base,x,input.context.c)
 }
 if !k{return nil,false}
 // Actual matched PF result tuple with same mutable MContext,
 // then independent Rule.execute replaces ancestor with returned node.
 pair:=&sourceMethodStrategyPair{out,input.context}
 return &sourceMethodStrategyPair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceMethodStrategyList[A any](s *sourceMethodStrategy,c *sourceMethodStrategyContext,v sourcewriterlist.List[A])(any,bool){
 return sourcewriterlist.MapQualified(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func sourceMethodStrategyVector[A any](s *sourceMethodStrategy,c *sourceMethodStrategyContext,v sourcewritervec.SourceWriterEffectVector[A])(any,bool){
 return sourcewritervec.Map(v,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};r,k:=s.visit(n,c);if !k{return no,false};v,k:=r.(A);return v,k})
}
func(s *sourceMethodStrategy)slot(v any,c *sourceMethodStrategyContext)(any,bool){
 if n,k:=v.(Node);k{return s.visit(n,c)}
 skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
 switch x:=v.(type){
 case sourcewriterlist.List[Exp]:return sourceMethodStrategyList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceMethodStrategyVector(s,c,x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourceMethodStrategyList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceMethodStrategyVector(s,c,x)
 case sourcewriterlist.List[*Trigger]:return sourceMethodStrategyList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceMethodStrategyVector(s,c,x)
 case sourcewriterlist.List[Stmt]:return sourceMethodStrategyList(s,c,x)
 case sourcewriterlist.List[Declaration]:return sourceMethodStrategyList(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourceMethodStrategyVector(s,c,x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourceMethodStrategyVector(s,c,x)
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
func(s *sourceMethodStrategy)children(n Node,c *sourceMethodStrategyContext)(Node,bool){
 rec:=s.recurse(n)
 var allowed scalachamp.Set[any]
 if rec.IsDefined(){
    // Original lifted Nil.toSet: canonical empty, contains each
    // original primary child without hash/equality callbacks.
    ops,k:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},func(a,b any)(bool,bool){return false,true},func(a,b any)(bool,bool){return false,false});if !k{return nil,false}
    allowed,k=scalachamp.Empty(ops,scalachamp.SetFactory);if !k{return nil,false}
 }
 children,k:=sourceTerminationPrimaryChildren(n);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
    if rec.IsDefined(){yes,k:=allowed.Contains(v);if !k||!yes{return v,k}}
    return s.slot(v,c)
 });if !k{return nil,false}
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
func(s *sourceMethodStrategy)visit(n Node,c *sourceMethodStrategyContext)(Node,bool){
 skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
 if !sourcePureFunctionNodeOwned(n)||s.active[n]||c==nil||c.owner!=s{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 nc:=c.addAncestor(n)
 next,k:=s.children(n,nc);if !k{return nil,false}
 pair,k:=s.rule(next,nc.replaceNode(next));if !k{return nil,false}
 return pair.node,true
}
func sourceMethodExecuteStrategy(b *MethodCheckBase,c *MContext,body *Seqn)(Stmt,bool){
 o,k:=sourceMethodContextFields(c);if !k||o.outer!=b{return nil,false}
 s:=sourceNewMethodStrategy(b,c)
 s.changed=false
 result,k:=s.visit(body,s.defaultContext.Get());if !k{return nil,false}
 s.changed=result!=body;if s.changed{result.InitProperties()}
 stmt,k:=result.(Stmt);return stmt,k
}
