// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala624–649 actual ContextVisitor, Strategy.scala211–218,
// 243–290,400–450,787–811,1126–1135. Selected unchanged TopDown route.
package silver

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourcePermissionInUnfolding struct{inside bool}
type sourcePermissionStrategy struct{
    accessPredicateInside bool
    active map[Node]bool
}
type sourcePermissionContext struct{
    ancestors *scopedSourceTriggerList[Node]
    custom *sourcePermissionInUnfolding
    strategy *sourcePermissionStrategy
}
type sourcePermissionRuleInput struct{node Node;context *sourcePermissionContext}
type sourcePermissionRuleOutput struct{node Node;context *sourcePermissionContext}
func(c *sourcePermissionContext)addAncestor(n Node)*sourcePermissionContext{
    return &sourcePermissionContext{sourceTriggerListAppend(c.ancestors,n),c.custom,c.strategy}
}
func(c *sourcePermissionContext)replaceNode(n Node)*sourcePermissionContext{
    // Original ancestorList.dropRight(1) ++ Seq(n).
    var prefix []Node
    for a:=c.ancestors;a!=nil&&a.tail!=nil;a=a.tail{prefix=append(prefix,a.head)}
    return &sourcePermissionContext{sourceTriggerListAppend(sourceTriggerListFromBuilderValues(prefix),n),c.custom,c.strategy}
}
func(c *sourcePermissionContext)updateContext(v *sourcePermissionInUnfolding)*sourcePermissionContext{
    return &sourcePermissionContext{c.ancestors,v,c.strategy}
}
func sourcePermissionAccessClass(n Node)bool{
    switch n.(type){
    case *FieldAccessPredicate,*PredicateAccessPredicate,*MagicWand:return true
    }
    return false
}
func(s *sourcePermissionStrategy)rule(n Node,c *sourcePermissionContext)*sourcePermissionRuleOutput{
    // ContextVisitor's wrapper PF is defined on every actual Node
    // tuple; separate guard and apply tuple, f invoked only on apply.
    _=&sourcePermissionRuleInput{n,c}
    input:=&sourcePermissionRuleInput{n,c}
    result:=input.context
    if sourcePermissionAccessClass(input.node)&&!result.custom.inside{
        s.accessPredicateInside=true
    }else if _,ok:=input.node.(*Unfolding);ok{
        result=result.updateContext(&sourcePermissionInUnfolding{true})
    }
    pair:=&sourcePermissionRuleOutput{input.node,result}
    return &sourcePermissionRuleOutput{pair.node,pair.context.replaceNode(pair.node)}
}
func sourcePermissionSameNode(a,b Node)(bool,bool){
    if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false}
    if a==b{return true,true}
    // All selected context rules return the original node. A change
    // is outside this actual side-effect visitor.
    return false,false
}
func(s *sourcePermissionStrategy)visit(n Node,c *sourcePermissionContext)(Node,bool){
    if c==nil||c.strategy!=s||!sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
    s.active[n]=true
    defer delete(s.active,n)
    // Original empty noRecursion ListBuffer has no matcher demand.
    rule:=s.rule(n,c.addAncestor(n))
    if rule.node!=n{return nil,false}
    // Default recursionFunc is empty, lift gives None and all children
    // are visited with the returned context, never sibling updates.
    next:=func(v Node)(Node,bool){return s.visit(v,rule.context)}
    return sourcePermissionSameChildren(n,next)
}
// Original same-node recursion in TopDown and Innermost has the same
// actual child mappings and repeated withChildren comparison.
func sourcePermissionSameChildren(n Node,next func(Node)(Node,bool))(Node,bool){
    nextExp:=func(v Exp)(Exp,bool){
        out,known:=next(v);if !known{return nil,false}
        e,ok:=out.(Exp);return e,ok
    }
    equalExp:=func(a,b Exp)(bool,bool){return sourcePermissionSameNode(a,b)}
    switch x:=n.(type){
    case *BackendType:if !sourceBackendTypeRewriteSame(x){return nil,false}
    case *ForPerm:
        result,known:=sourceRewriteForPermChildren(x,next,sourcePermissionSameNode);if !known||result!=x{return nil,false}
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
        result,known:=sourceExplicitCollectionTransform(n.(Exp),nextExp,equalExp);if !known||result!=n{return nil,false}
    case *Forall,*Exists:
        result,known:=ScopedSourceRewriteQuantifierChildren(n.(QuantifiedExp),next,sourcePermissionSameNode)
        if !known||result!=n{return nil,false}
    case *Trigger:
        result,known:=ScopedSourceRewriteTriggerChildren(x,nextExp,equalExp)
        if !known||result!=x{return nil,false}
    case *BackendFuncApp:
        result,k:=sourceBackendAppTransform(x,nextExp,equalExp);if !k||result!=x{return nil,false}
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){
            result,known:=ScopedSourceRewriteFuncAppList(x,nextExp,equalExp)
            if !known||result!=x{return nil,false}
            return x,true
        }
        name,args,known:=ScopedSourceFuncAppReadChildren(x);if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        same,known:=ScopedSourceFuncAppChildrenEqual(x,name,mapped,equalExp)
        if !known||!same{return nil,false}
    case *DomainType:
        if ScopedSourceListDomainTypeMarked(x){if !sourcePermissionListDomainTypeSame(x,next){return nil,false}}else if ScopedSourceEmptyDomainTypeMarked(x){if !sourcePermissionEmptyDomainTypeSame(x){return nil,false}}else if ScopedSourceVectorDomainTypeMarked(x){if !sourcePermissionVectorDomainTypeSame(x,next){return nil,false}}else if !sourcePermissionDomainTypeSame(x,next){return nil,false}
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){
            if !sourcePermissionDomainAppMapNSame(x,next,nextExp,equalExp){return nil,false}
            return x,true
        }
        if scopedSourceDomainAppList1Marked(x){
            if !sourcePermissionDomainAppList1Same(x,next,nextExp,equalExp){return nil,false}
            return x,true
        }
        if scopedSourceDomainAppVec1Marked(x){
            if !sourcePermissionDomainAppVec1Same(x,next,nextExp,equalExp){return nil,false}
            return x,true
        }
        name,args,types,known:=ScopedSourceDomainAppReadChildren(x);if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        // Actual empty Map.map retains canonical Map0, no entry callback.
        mappedTypes,known:=types.MapEmpty();if !known{return nil,false}
        same,known:=ScopedSourceDomainAppChildrenEqual(x,name,mapped,mappedTypes,equalExp)
        if !known||!same{return nil,false}
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){result,known:=sourcePredicateAccessListTransform(x,nextExp,equalExp);if !known||result!=x{return nil,false};return x,true}
        args,name,known:=ScopedSourcePredicateAccessReadChildren(x);if !known{return nil,false}
        mapped,known:=args.Map(nextExp);if !known{return nil,false}
        same,known:=ScopedSourcePredicateAccessChildrenEqual(x,mapped,name,equalExp)
        if !known||!same{return nil,false}
    case *FieldAccessPredicate:
        if ScopedSourceAccessPermissionMarked(x){
            result,known:=sourceAccessOptionTransform(x,nextExp,equalExp)
            if !known||result!=x{return nil,false}
            return x,true
        }
        loc,perm,known:=ScopedSourceFieldAccessPredicateReadChildren(x);if !known{return nil,false}
        mappedLoc,known:=nextExp(loc);if !known{return nil,false}
        mappedPerm,known:=sourcePermissionMapOption(perm,nextExp);if !known{return nil,false}
        if !sourcePermissionAccessChildrenSame(x,loc,mappedLoc,perm,mappedPerm,equalExp){return nil,false}
    case *PredicateAccessPredicate:
        if ScopedSourceAccessPermissionMarked(x){
            result,known:=sourceAccessOptionTransform(x,nextExp,equalExp)
            if !known||result!=x{return nil,false}
            return x,true
        }
        loc,perm,known:=ScopedSourcePredicateAccessPredicateReadChildren(x);if !known{return nil,false}
        mappedLoc,known:=nextExp(loc);if !known{return nil,false}
        mappedPerm,known:=sourcePermissionMapOption(perm,nextExp);if !known{return nil,false}
        if !sourcePermissionAccessChildrenSame(x,loc,mappedLoc,perm,mappedPerm,equalExp){return nil,false}
    default:
        result,known:=sourcePermissionFixedStrategy(n,next)
        if !known||result!=n{return nil,false}
    }
    return n,true
}
func sourcePermissionMapOption(perm rt.Option[Exp],f func(Exp)(Exp,bool))(rt.Option[Exp],bool){
    no:=rt.None[Exp]()
    v,ok:=perm.Unpack();if !ok{return no,true}
    mapped,known:=f(v);if !known{return no,false}
    // Actual original Some wrapper recreated, existing native
    // discriminator/payload projection (Option identity held).
    return rt.Some(mapped),true
}
func sourcePermissionAccessChildrenSame(n Node,originalLoc,mappedLoc Exp,original,mapped rt.Option[Exp],equal func(Exp,Exp)(bool,bool))bool{
    children:=n.Children()
    if len(children)!=2{return false}
    loc,ok:=children[0].(Exp)
    if !ok||loc!=originalLoc{return false}
    same,known:=equal(loc,mappedLoc);if !known||!same{return false}
    perm,ok:=children[1].(rt.Option[Exp]);if !ok{return false}
    // Technical projection correspondence only; source equality is
    // the independent mapped Option comparison below.
    v,defined:=perm.Unpack();old,oldDefined:=original.Unpack()
    if defined!=oldDefined||defined&&v!=old{return false}
    same,known=ScopedSourceExpOptionEqual(perm,mapped,equal)
    return known&&same
}
type sourcePermissionAccessExtract struct{loc ResourceAccess;perm Exp}
func sourcePermissionShapeCheckResult(q *Forall)(*scopedSourceTriggerList[*ConsistencyError],bool){
    strategy:=&sourcePermissionStrategy{active:make(map[Node]bool)}
    context:=&sourcePermissionContext{custom:&sourcePermissionInUnfolding{false},strategy:strategy}
    exp:=q.Exp()
    result,known:=strategy.visit(exp,context)
    if !known||result!=exp{return nil,false}
    // Strategy root unchanged, no InitProperties. Actual final shape
    // match is demanded only when accessPredicateInside is true.
    if !strategy.accessPredicateInside{return nil,true}
    if _,ok:=exp.(*Implies);ok{return nil,true}
    if sourcePermissionAccessClass(exp){
        a:=exp.(AccessPredicate)
        // Actual AccessPredicate.unapply forms Some(Tuple2(loc,perm))
        // even though the final pattern does not use either value.
        _=sourceoption.Some(&sourcePermissionAccessExtract{a.Loc(),a.Perm()})
        return nil,true
    }
    return sourceTriggerListCons(NewConsistencyError("Quantified permissions must have an implication as expression, with the access predicate in its right-hand side.",exp.Pos()),nil),true
}
func sourcePermissionShapeCheck(q *Forall)(*scopedSourceTriggerList[*ConsistencyError],bool){
    if ScopedSourceLibraryQuantifierMarked(q){if _,known:=sourceLibraryQuantifierFields(q);!known{return nil,false}}else if _,known:=scopedSourceLowerQuantifierFields(q);!known{return nil,false}
    _,known:=q.checkQuantifiedPermission.GetQualified(func()([]*ConsistencyError,bool){
        result,known:=sourcePermissionShapeCheckResult(q)
        if !known{return nil,false}
        q.sourcePermissionShapeCheck=result
        q.sourcePermissionShapeCheckKnown=true
        return sourceTriggerListValues(result),true
    },func(native []*ConsistencyError)bool{
        if !q.sourcePermissionShapeCheckKnown{return false}
        values:=sourceTriggerListValues(q.sourcePermissionShapeCheck)
        if len(native)!=len(values){return false}
        for i,v:=range values{if native[i]!=v{return false}}
        return true
    })
    if !known{return nil,false}
    return q.sourcePermissionShapeCheck,true
}
