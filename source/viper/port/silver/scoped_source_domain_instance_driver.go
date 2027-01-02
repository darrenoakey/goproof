// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.substitute, Ast.transform default
// Innermost and Strategy.scala507–555 selected source driver.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
type sourceDomainInstanceStrategy struct{
    program *Program;sub sourceTypeSubstitution
    mode *rt.EnumValue;changed,force bool
    defaultContext sourceoption.Option[*sourceDomainInstanceContext]
    noRecursion *sourceRefuteNoRecursion
    active map[Node]bool
    recurse func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool)
}
type sourceDomainInstanceContext struct{owner *sourceDomainInstanceStrategy}
func(c *sourceDomainInstanceContext)addAncestor(Node)*sourceDomainInstanceContext{return c}
func(c *sourceDomainInstanceContext)replaceNode(Node)*sourceDomainInstanceContext{return c}
type sourceDomainInstancePair struct{node Node;context *sourceDomainInstanceContext}
func sourceNewDomainInstanceStrategy(p *Program,s sourceTypeSubstitution)*sourceDomainInstanceStrategy{
    o:=&sourceDomainInstanceStrategy{program:p,sub:s,mode:Traverse.TopDown(),defaultContext:sourceoption.None[*sourceDomainInstanceContext](),noRecursion:&sourceRefuteNoRecursion{},active:make(map[Node]bool)}
    o.recurse=func(Node)(sourceoption.Option[sourcewriterlist.List[any]],bool){return sourceoption.None[sourcewriterlist.List[any]](),true}
    o.defaultContext=sourceoption.Some(&sourceDomainInstanceContext{o})
    o.mode=Traverse.Innermost()
    return o
}
func(s *sourceDomainInstanceStrategy)rule(n Node,c *sourceDomainInstanceContext)(*sourceDomainInstancePair,bool){
    if c==nil||c.owner!=s{return nil,false}
    probe:=&sourceDomainInstancePair{n,c};matched,k:=sourceDomainInstanceSubstituteProbe(probe.node);if !k{return nil,false}
    if !matched{return &sourceDomainInstancePair{n,c},true}
    input:=&sourceDomainInstancePair{n,c}
    // Original PF original case extractor independently repeated
    // by application, recursive substitute calls each fresh Strategy.
    next,k:=sourceDomainInstanceSubstituteApply(input.node,s.sub,s.program,func(n Node)(Node,bool){return sourceDomainInstanceSubstitute(n,s.sub,s.program)});if !k{return nil,false}
    pair:=&sourceDomainInstancePair{next,input.context}
    return &sourceDomainInstancePair{pair.node,pair.context.replaceNode(pair.node)},true
}
func sourceDomainInstanceStrategyList[A any](s *sourceDomainInstanceStrategy,c *sourceDomainInstanceContext,x sourcewriterlist.List[A])(any,bool){
    return sourcewriterlist.MapQualified(x,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};changed,k:=s.visit(n,c);if !k{return no,false};v,k:=changed.(A);return v,k})
}
func sourceDomainInstanceStrategyVector[A any](s *sourceDomainInstanceStrategy,c *sourceDomainInstanceContext,x sourcewritervec.SourceWriterEffectVector[A])(any,bool){
    return sourcewritervec.Map(x,func(a A)(A,bool){var no A;n,k:=any(a).(Node);if !k{return no,false};changed,k:=s.visit(n,c);if !k{return no,false};v,k:=changed.(A);return v,k})
}
func(s *sourceDomainInstanceStrategy)slot(v any,c *sourceDomainInstanceContext)(any,bool){
    if n,k:=v.(Node);k{return s.visit(n,c)}
    skip,k:=s.noRecursion.contains(v);if !k{return nil,false};if skip{return v,true}
    switch x:=v.(type){
    case sourcewriterlist.List[Exp]:return sourceDomainInstanceStrategyList(s,c,x)
    case sourcewriterlist.List[*LocalVarDecl]:return sourceDomainInstanceStrategyList(s,c,x)
    case sourcewriterlist.List[AnyLocalVarDecl]:return sourceDomainInstanceStrategyList(s,c,x)
    case sourcewriterlist.List[*Trigger]:return sourceDomainInstanceStrategyList(s,c,x)
    case sourcewritervec.SourceWriterEffectVector[Exp]:return sourceDomainInstanceStrategyVector(s,c,x)
    case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourceDomainInstanceStrategyVector(s,c,x)
    case sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]:return sourceDomainInstanceStrategyVector(s,c,x)
    case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourceDomainInstanceStrategyVector(s,c,x)
    case sourceoption.Option[string]:
        if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
        y,k:=s.slot(x.Get(),c);if !k{return nil,false};a,k:=y.(string);if !k{return nil,false};return sourceoption.Some(a),true
    case sourceoption.Option[Exp]:
        if !x.Known(){return nil,false};if x.IsEmpty(){return x,true}
        y,k:=s.visit(x.Get(),c);if !k{return nil,false};a,k:=y.(Exp);if !k{return nil,false};return sourceoption.Some(a),true
    case string,bool:return x,true
    default:return nil,false
    }
}
func sourceDomainInstanceChangedNode(n Node,mapped sourcewriterlist.List[any])(Node,bool){
    switch x:=n.(type){
    case *DomainFunc:return sourceDomainInstanceChangedFunc(x,mapped)
    case *LocalVarDecl,*UnnamedLocalVarDecl:return sourceDomainInstanceChangedDecl(n,mapped)
    case *NamedDomainAxiom,*AnonymousDomainAxiom:return sourcePIMemberChanged(n,mapped)
    case *FuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:return sourcePIExpressionChanged(n,mapped)
    case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:return sourcePIFixedChanged(n,mapped)
    default:return nil,false
    }
}
func(s *sourceDomainInstanceStrategy)visit(n Node,c *sourceDomainInstanceContext)(Node,bool){
    skip,k:=s.noRecursion.contains(n);if !k{return nil,false};if skip{return n,true}
    if !sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
    s.active[n]=true;defer delete(s.active,n)
    // Innermost executes rule with addAncestor before recursion;
    // if the returned node changed by identity, no child traversal.
    pair,k:=s.rule(n,c.addAncestor(n));if !k{return nil,false}
    if pair.node!=n{return pair.node,true}
    rec,k:=s.recurse(pair.node);if !k||!rec.Known()||rec.IsDefined(){return nil,false}
    children,k:=sourceTerminationPrimaryChildren(pair.node);if !k{return nil,false}
    mapped,k:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){return s.slot(v,pair.context)});if !k{return nil,false}
    original,k:=sourceTerminationPrimaryChildren(pair.node);if !k{return nil,false}
    same,k:=sourcewriterlist.Equal(original,mapped,func(a,b any)(bool,bool){return sourceTerminationSilverSlotEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
    if same{return pair.node,true}
    return sourceDomainInstanceChangedNode(pair.node,mapped)
}
func sourceDomainInstanceSubstitute(n Node,s sourceTypeSubstitution,p *Program)(Node,bool){
    if !sourcePureFunctionNodeOwned(n)||!s.known(){return nil,false}
    o:=sourceNewDomainInstanceStrategy(p,s)
    if o.mode!=Traverse.Innermost()||o.force||!o.defaultContext.Known()||o.defaultContext.IsEmpty(){return nil,false}
    o.changed=false
    result,k:=o.visit(n,o.defaultContext.Get());if !k{return nil,false}
    o.changed=result!=n;if o.changed{result.InitProperties()}
    return result,true
}
