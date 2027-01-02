// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ViperStrategy.Slim/Rule/TopDown and default Innermost for selected parsed products;
// SimpleContext addAncestor/replaceNode retains actual same context.
package silver
type sourceParsedSlimContext struct{strategy *sourceParsedSlimStrategy}
type sourceParsedSlimRulePair struct{node Node;context *sourceParsedSlimContext}
type sourceParsedSlimStrategy struct{
 defined func(Node)(bool,bool)
 apply func(Node)(Node,bool)
 context *sourceParsedSlimContext
 active map[Node]bool
 innermost bool
}
func newSourceParsedSlimStrategy(defined func(Node)bool,apply func(Node)(Node,bool))*sourceParsedSlimStrategy{
 if defined==nil{return nil}
 return newSourceParsedSlimStrategyQualified(func(n Node)(bool,bool){return defined(n),true},apply)
}
func newSourceParsedSlimStrategyQualified(defined func(Node)(bool,bool),apply func(Node)(Node,bool))*sourceParsedSlimStrategy{
 s:=&sourceParsedSlimStrategy{defined:defined,apply:apply,active:make(map[Node]bool)}
 s.context=&sourceParsedSlimContext{s};return s
}
func(s *sourceParsedSlimStrategy)executeRule(n Node,c *sourceParsedSlimContext)(*sourceParsedSlimRulePair,bool){
 if c==nil||c.strategy!=s||s.defined==nil||s.apply==nil{return nil,false}
 // Actual SimpleContext.addAncestor same c; Rule.isDefinedAt fresh pair.
 probe:=&sourceParsedSlimRulePair{n,c}
 defined,known:=s.defined(probe.node);if !known{return nil,false}
 if defined{
    input:=&sourceParsedSlimRulePair{n,c}
    value,known:=s.apply(input.node);if !known||!sourceParsedProductAdmitted(value){return nil,false}
    pair:=&sourceParsedSlimRulePair{value,input.context}
    // Original SimpleContext.replaceNode returns same context.
    return &sourceParsedSlimRulePair{pair.node,pair.context},true
 }
 return &sourceParsedSlimRulePair{n,c},true
}
func(s *sourceParsedSlimStrategy)visit(n Node,c *sourceParsedSlimContext)(Node,bool){
 if !sourceParsedProductAdmitted(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 // Default noRecursion buffer empty. TopDown always descends into the
 // rule result, unlike Innermost, even when changed.
 pair,known:=s.executeRule(n,c);if !known{return nil,false}
 next:=pair.node
 // Actual default Ast.transform Innermost stops child descent on
 // changed reference; TopDown still descends into the rule result.
 if s.innermost&&next!=n{return next,true}
 if next!=n{
    if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)
 }
 // Default recursionFunc.lift returns None, no filtering callback.
 rewrite:=func(child Node)(Node,bool){return s.visit(child,pair.context)}
 equal:=sourceParsedNodeEqual
 nextExp:=func(e Exp)(Exp,bool){v,known:=rewrite(e);if !known{return nil,false};out,ok:=v.(Exp);return out,ok}
 equalExp:=func(a,b Exp)(bool,bool){return equal(a,b)}
 switch x:=next.(type){
 case *Program:return ScopedSourceRewriteProgramChildren(x,rewrite,equal)
 case *Domain:return ScopedSourceRewriteDomainChildren(x,rewrite,equal)
 case *DomainFunc:return sourceRewriteParsedDomainFuncChildren(x,rewrite,equal)
 case *Function:return ScopedSourceRewriteLibraryFunctionChildren(x,rewrite,equal)
 case *Predicate:return sourceRewriteParsedPredicateChildren(x,rewrite,equal)
 case *Method:return sourceRewriteParsedMethodChildren(x,rewrite,equal)
 case *Seqn:return sourceRewriteParsedSeqnChildren(x,rewrite,equal)
 case *Label:return sourceRewriteParsedLabelChildren(x,rewrite,equal)
 case *While:return sourceRewriteParsedWhileChildren(x,rewrite,equal)
 case *Quasihavoc,*Quasihavocall:return sourceRewriteParsedHavocChildren(next.(Stmt),rewrite,equal)
 case *NamedDomainAxiom,*AnonymousDomainAxiom,*UnnamedLocalVarDecl,
      *Assert,*Assume,*Inhale,*Exhale,*Fold,*Unfold,*LocalVarAssign,*FieldAssign,*If,*Goto,*Package,*Apply:
    return sourceRewriteParsedFixedChildren(next,rewrite,equal)
 case *ForPerm:return sourceRewriteForPermChildren(x,rewrite,equal)
 case *Forall,*Exists:return ScopedSourceRewriteQuantifierChildren(next.(QuantifiedExp),rewrite,equal)
 case *Trigger:return ScopedSourceRewriteTriggerChildren(x,nextExp,equalExp)
 case *FuncApp:
    if ScopedSourceFuncAppListMarked(x){return ScopedSourceRewriteFuncAppList(x,nextExp,equalExp)}
 case *DomainFuncApp:
    // These existing selected source Map1/MapN transformers model the
    // original complete key/value/args maps and repeated equality on
    // unchanged same-node results. Changed general Map held.
    if scopedSourceDomainAppMapNMarked(x){return x,sourcePermissionDomainAppMapNSame(x,rewrite,nextExp,equalExp)}
    if scopedSourceDomainAppList1Marked(x){return x,sourcePermissionDomainAppList1Same(x,rewrite,nextExp,equalExp)}
    if scopedSourceDomainAppVec1Marked(x){return x,sourcePermissionDomainAppVec1Same(x,rewrite,nextExp,equalExp)}
 }
 // Selected reviewed expression/type fixed products; unknown and
 // broader Map/collection source children explicitly technical.
 return sourcePermissionTransformChildren(next,rewrite)
}
func(s *sourceParsedSlimStrategy)execute(root Node)(Node,bool){
 if s==nil||s.context==nil{return nil,false}
 result,known:=s.visit(root,s.context);if !known{return nil,false}
 // Original selectStrat only changed whole root initProperties.
 if result!=root{result.InitProperties()}
 return result,true
}
func(s *sourceParsedSlimStrategy)executeInnermost(root Node)(Node,bool){
 if s==nil{return nil,false};s.innermost=true
 return s.execute(root)
}
