// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ImpureAssumeRewriter.scala35–91/229 actual Context top-down rule,
// Strategy.scala430–445,1121–1133 and original second Assume match.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceAssumeRuleTuple struct{node Node;context *sourceAssumeContext}
func(s *sourceAssumeContextStrategy)rule(n Node,c *sourceAssumeContext)(*sourceAssumeRuleTuple,bool){
 if !sourcePermissionNodeProductAdmitted(n)||c==nil||c.strategy!=s{return nil,false}
 // Actual Rule.isDefinedAt fresh tuple, then independent apply
 // tuple only for original three selected rule variants.
 probe:=&sourceAssumeRuleTuple{n,c}
 switch probe.node.(type){
 case *Implies,*FieldAccessPredicate,*PredicateAccessPredicate:
 default:return &sourceAssumeRuleTuple{n,c},true
 }
 input:=&sourceAssumeRuleTuple{n,c}
 var result Node
 var ctx *sourceAssumeContext
 switch actual:=input.node.(type){
 case *Implies:
    condition:=NewAnd(input.context.condition,actual.Left(),NoPosition,NoInfo,NoTrafos)
    result=actual;ctx=input.context.updateContext(condition)
 case *FieldAccessPredicate:
    out,known:=s.owner.sourceAssumeFieldRule(actual,input.context.condition,input.context.ancestors,s.context,s.state,s.simplify)
    if !known{return nil,false}
    result=out;ctx=input.context
 case *PredicateAccessPredicate:
    out,known:=s.owner.sourceAssumePredicateRule(actual,s.program,input.context.condition,input.context.ancestors,input.context.parentOption,s.context,s.state,s.simplify)
    if !known{return nil,false}
    result=out;ctx=input.context
 }
 pair:=&sourceAssumeRuleTuple{result,ctx}
 if !sourcePermissionNodeProductAdmitted(pair.node){return nil,false}
 // Rule.execute updates the last ancestor only after a matched rule.
 return &sourceAssumeRuleTuple{pair.node,pair.context.replaceNode(pair.node)},true
}
func(s *sourceAssumeContextStrategy)visit(n Node,c *sourceAssumeContext)(Node,bool){
 if c==nil||c.strategy!=s||!sourcePermissionNodeProductAdmitted(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 // Original TopDown rule on context.addAncestor, then actual full
 // source child mapping of returned node with its returned context.
 // Original default noRecursion/lift(None) has no extra callback.
 result,known:=s.rule(n,c.addAncestor(n));if !known{return nil,false}
 next:=result.node
 if next!=n{
    if s.active[next]{return nil,false};s.active[next]=true;defer delete(s.active,next)
 }
 return sourcePermissionTransformChildren(next,func(child Node)(Node,bool){return s.visit(child,result.context)})
}
func(o *ImpureAssumeRewriterT)sourceAssumeRewrite(e Exp,p *Program,state *sourceImpureAssumeState,simplify func(Exp)(Exp,bool))(Exp,bool){
 if o==nil||state==nil||state.owner!=o||simplify==nil{return nil,false}
 // Original mutable Map.empty before ViperStrategy.Context initial
 // TrueLit() and actual partial-context default empty ancestor List.
 context,known:=sourceAssumeResources();if !known{return nil,false}
 s:=&sourceAssumeContextStrategy{context:context,owner:o,state:state,program:p,simplify:simplify,active:make(map[Node]bool)}
 condition:=NewTrueLit(NoPosition,NoInfo,NoTrafos)
 rootContext:=sourceNewAssumeContext(sourcewriterlist.Nil[Node](),condition,s)
 result,known:=s.visit(e,rootContext);if !known{return nil,false}
 out,ok:=result.(Exp);if !ok{return nil,false}
 if result!=e{result.InitProperties()}
 return out,true
}
func(o *ImpureAssumeRewriterT)sourceAssumeSecondRule(a *Assume,p *Program,state *sourceImpureAssumeState,simplify func(Exp)(Exp,bool))(Node,bool){
 if !sourceParsedProductAdmitted(a){return nil,false}
 rewritten,known:=o.sourceAssumeRewrite(a.Exp(),p,state,simplify);if !known{return nil,false}
 inhale:=NewInhale(rewritten,a.Pos(),a.Info(),a.ErrT())
 return sourceImpureAssumeRewriteInhale(inhale)
}
