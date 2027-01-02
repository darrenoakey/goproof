// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala reduceTree application collection;
// Triggers.scala65–94 modifyPossibleTriggers; Visitor.scala199–203;
// Nodes.scala fixed source subnode Lists. Selected actual reducer,
// no arbitrary source collection factory or active generator dispatch.
package silver

import(
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
)

// Selected fixed List and actual marked lower function applications,
// nested quantifiers and explicit/auto Trigger subnode products.
// Other collection/extension factories remain held.
func scopedSourceTriggerCollectorNode(n Node)bool{
    if _,ok:=n.(Type);ok{return sourceTriggerSubnodeOwner(n)}
    switch x:=n.(type){
    case *Forall:
        _,known:=scopedSourceLowerQuantifierFields(x);return known
    case *Exists:
        _,known:=scopedSourceLowerQuantifierFields(x);return known
    case *Trigger:
        if ScopedSourceExplicitTriggerMarked(x){_,known:=ScopedSourceExplicitTriggerTerms(x);return known}
        _,known:=sourceGeneratedTriggerTerms(x);return known
    case *FuncApp:
        args,known:=ScopedSourceFuncAppArgs(x)
        return known&&args.lowerMarked
    case *DomainFuncApp:
        _,_,known:=ScopedSourceDomainAppFields(x)
        return known
    case *LocalVar,*LocalVarDecl,*Let,*IntLit,*TrueLit,*FalseLit,*NullLit,
        *FieldAccess,*Not,*Minus,*And,*Or,*Implies,*Add,*Sub,*Mul,*Div,*Mod,
        *LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*CondExp,*Old,*LabelledOld,
        *Asserting,*InhaleExhaleExp,*SeqIndex,*SeqLength,*MapLookup,*MapContains:
        return scopedSourceTriggerRelevantNode(n)
    default:return false
    }
}

// Selected actual results.flatten where the enclosing source children's
// result sequence is List. Fresh builder result, canonical Nil if empty.
func sourceTriggerFlattenListApplications(children scopedSourceTriggerAppChildren)(*scopedSourceTriggerList[scopedSourceTriggerApplication],bool){
    flattened,known:=children.flatten()
    if !known||flattened.vectorMarked{return nil,false}
    return flattened.list,true
}

// Actual default TriggerGeneration.modifyPossibleTriggers selected
// non-possible Old/LabelledOld and Let. Original PF domain then apply
// matches the same concrete source occurrence. Old wrappers use each
// collected expression's own metadata, not the enclosing Old metadata.
func scopedSourceModifyTriggerApplications(n Node,children scopedSourceTriggerAppChildren,
    relevant scopedSourceTriggerNeededVars,owner *DefaultTriggerGenerationT)(scopedSourceTriggerAppSeq,bool){
    var no scopedSourceTriggerAppSeq
    switch x:=n.(type){
    case *Old:
        flattened,known:=sourceTriggerFlattenListApplications(children)
        if !known{return no,false}
        var out []scopedSourceTriggerApplication
        for cell:=flattened;cell!=nil;cell=cell.tail{
            a:=cell.head
            if _,known:=sourceTriggerExpressionKeyClass(a.exp);!known{return no,false}
            exp:=a.exp
            out=append(out,scopedSourceTriggerApplication{exp:NewOld(exp,exp.Pos(),exp.Info(),exp.ErrT()),covered:a.covered,extra:a.extra})
        }
        return scopedSourceTriggerAppSeq{list:sourceTriggerListFromBuilderValues(out)},true
    case *LabelledOld:
        label:=x.OldLabel()
        flattened,known:=sourceTriggerFlattenListApplications(children)
        if !known{return no,false}
        var out []scopedSourceTriggerApplication
        for cell:=flattened;cell!=nil;cell=cell.tail{
            a:=cell.head
            if _,known:=sourceTriggerExpressionKeyClass(a.exp);!known{return no,false}
            exp:=a.exp
            out=append(out,scopedSourceTriggerApplication{exp:NewLabelledOld(exp,label,exp.Pos(),exp.Info(),exp.ErrT()),covered:a.covered,extra:a.extra})
        }
        return scopedSourceTriggerAppSeq{list:sourceTriggerListFromBuilderValues(out)},true
    case *Let:
        variable,expression,body:=x.Variable(),x.Exp(),x.Body()
        if !scopedSourceTriggerCollectorNode(variable){return no,false}
        flattened,known:=sourceTriggerFlattenListApplications(children)
        if !known{return no,false}
        var out []scopedSourceTriggerApplication
        for cell:=flattened;cell!=nil;cell=cell.tail{
            a:=cell.head
            used,known:=scopedSourceTriggerContainsLocal(body,variable.LocalVar(),make(map[Node]bool))
            if !known{return no,false}
            covered,known:=sourceTriggerListFilter(a.covered,func(cv *LocalVar)(bool,bool){
                same,known:=SourceLocalVarEqual(cv,variable.LocalVar())
                return !same,known
            })
            if !known{return no,false}
            if used{
                // Original relevantVars.filter(rv => e.contains(rv))
                // on retained Vector, strict complete before concat
                // (even when following condition produces None).
                filtered,known:=scopedSourceTriggerRelevantFilter(relevant,expression)
                if !known{return no,false}
                // List ++ non-List Vector uses a fresh strict List
                // builder, including a zero-size Vector suffix.
                covered=sourceTriggerListFromBuilderValues(append(sourceTriggerListValues(covered),filtered.values...))
            }else{
                // Original Seq() is Nil; List.::: retains left.
                covered=sourceTriggerListConcat(covered,nil)
            }
            // Actual conditional Some/None flatMap. Fresh source
            // tuple and Some only on successful replace; existing
            // application value projection remains held physically.
            var next sourceoption.Option[*scopedSourceTriggerApplication]
            if used&&owner.IsForbiddenInTrigger(expression){
                next=sourceoption.None[*scopedSourceTriggerApplication]()
            }else{
                original:=variable.LocalVar()
                term,known:=scopedSourceTransformTriggerOccurrence(a.exp,make(map[Exp]bool),scopedSourceTriggerReplaceRule(original,expression))
                if !known{return no,false}
                if term!=a.exp{term.InitProperties()}
                if _,known:=sourceTriggerExpressionKeyClass(term);!known{return no,false}
                next=sourceoption.Some(&scopedSourceTriggerApplication{exp:term,covered:covered,extra:a.extra})
            }
            if next.IsDefined(){out=append(out,*next.Get())}
        }
        return scopedSourceTriggerAppSeq{list:sourceTriggerListFromBuilderValues(out)},true
    default:
        return children.flatten()
    }
}

// Actual reduceTree: original child subresults are all evaluated in
// order before current node matching. A possible original application
// runs its selected source argument map and exact application suffix;
// otherwise use the actual selected modifyPossibleTriggers branch.
func scopedSourceReduceTriggerApplications(n Node,p *scopedSourceQuantifierTriggerPrefix,
    nested *scopedSourceTriggerList[*LocalVar],relevant scopedSourceTriggerNeededVars,
    active map[Node]bool)(scopedSourceTriggerAppSeq,bool){
    var no scopedSourceTriggerAppSeq
    if !scopedSourceTriggerCollectorNode(n)||active[n]{return no,false}
    active[n]=true
    defer delete(active,n)
    var children scopedSourceTriggerAppChildren
    reduce:=func(child Node)(scopedSourceTriggerAppSeq,bool){
        return scopedSourceReduceTriggerApplications(child,p,nested,relevant,active)
    }
    fixed:=func()(scopedSourceTriggerAppChildren,bool){
        subnodes:=Nodes.Subnodes(n)
        mapped:=make([]scopedSourceTriggerAppSeq,len(subnodes))
        for i,child:=range subnodes{
            result,known:=reduce(child);if !known{return scopedSourceTriggerAppChildren{},false}
            mapped[i]=result
        }
        return scopedSourceTriggerAppChildren{listProjection:mapped},true
    }
    vector:=func(subnodes sourcewritervec.SourceWriterEffectVector[Node],known bool)(scopedSourceTriggerAppChildren,bool){
        if !known{return scopedSourceTriggerAppChildren{},false}
        mapped,known:=sourcewritervec.Map(subnodes,reduce)
        if !known{return scopedSourceTriggerAppChildren{},false}
        return scopedSourceTriggerAppChildren{vector:mapped,vectorMarked:true},true
    }
    // Actual Nodes subnode collection determines result map and
    // flatten factory; no fixed List substitution for source Vector.
    var known bool
    switch x:=n.(type){
    case *Forall:
        children,known=vector(ScopedSourceLowerQuantifierSubnodes(x))
    case *Exists:
        children,known=vector(ScopedSourceLowerQuantifierSubnodes(x))
    case *Trigger:
        if ScopedSourceExplicitTriggerMarked(x){children,known=vector(ScopedSourceExplicitTriggerSubnodes(x))}else{children,known=fixed()}
    case *FuncApp:
        children,known=vector(ScopedSourceLowerFuncAppSubnodes(x))
    case *DomainFuncApp:
        children,known=vector(ScopedSourceDomainAppSubnodes(x))
    case *PredicateAccess:
        if x.sourcePredicateArgs.lowerMarked{children,known=vector(ScopedSourceLowerPredicateAccessSubnodes(x))}else{children,known=fixed()}
    default:
        children,known=fixed()
    }
    if !known{return no,false}
    // GenericTriggerGenerator's private PossibleTrigger alias is Exp,
    // not Silver's PossibleTrigger trait. Actual predicate once on Exp.
    if exp,ok:=n.(Exp);ok{
        if scopedSourceTriggerVectorAppClass(exp){
            app,possible,known:=scopedSourceBeginTriggerVectorApplication(p.generator,exp)
            if !known{return no,false}
            if possible{
                processed,known:=scopedSourceProcessTriggerVectorArguments(app)
                if !known{return no,false}
                return scopedSourceFinishTriggerVectorApplication(processed,nested,relevant,p.contained,children)
            }
        }else{
            app,possible,known:=scopedSourceBeginTriggerApplication(p.generator,exp)
            if !known{return no,false}
            if possible{
                processed,known:=scopedSourceProcessLocalVarTriggerArguments(app)
                if !known{return no,false}
                return scopedSourceFinishTriggerApplication(processed,nested,relevant,p.contained,children)
            }
        }
    }
    return scopedSourceModifyTriggerApplications(n,children,relevant,p.generator)
}

// Original selected getFunctionAppsContaining and actual reduceTree
// List/Vector result. No public generator/AutoTrigger dispatch change.
func scopedSourceCollectTriggerApplications(p *scopedSourceQuantifierTriggerPrefix)(scopedSourceTriggerAppSeq,bool){
    if !p.bound(){return scopedSourceTriggerAppSeq{},false}
    nested,relevant,known:=scopedSourceDiscoverTriggerRelevant(p)
    if !known{return scopedSourceTriggerAppSeq{},false}
    return scopedSourceReduceTriggerApplications(p.body,p,nested,relevant,make(map[Node]bool))
}

// Actual retained relevant Vector filter, all predicates once in
// source order. Fitting compact Vector retains all-pass receiver,
// canonical empty or fresh positive on a rejecting predicate.
func scopedSourceTriggerRelevantFilter(v scopedSourceTriggerNeededVars,e Exp)(scopedSourceTriggerNeededVars,bool){
    if !v.known(){return scopedSourceTriggerNeededVars{},false}
    var selected []*LocalVar
    for _,rv:=range v.values{
        found,known:=scopedSourceTriggerContainsLocal(e,rv,make(map[Node]bool))
        if !known{return scopedSourceTriggerNeededVars{},false}
        if found{selected=append(selected,rv)}
    }
    if len(selected)==len(v.values){return v,true}
    return v.fresh(selected)
}
