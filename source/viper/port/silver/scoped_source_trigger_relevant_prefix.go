// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala nestedBoundVars and additionalRelevantVars;
// Triggers.scala91–94; Ast.scala172–174; Visitor.scala15–20,109–114,
// 139–143 and 199–203. Selected actual source pre-application
// variable traversal only, no active generator dispatch.
package silver

import(
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewritervec"
)

// Actual selected source Nodes.subnodes occurrence admission. The
// preceding contained-vars collector cuts Let children at its own
// callback; this independent original traversal does not cut them.
// Nested quantifier with nonempty trigger collections remains held
// until those original trigger child collection witnesses are bound.
func scopedSourceTriggerRelevantNode(n Node)bool{
    if scopedSourceTriggerContainedNode(n){return true}
    if e,ok:=n.(Exp);ok{
        if _,known:=sourceTriggerExpressionKeyClass(e);known{return true}
    }
    switch q:=n.(type){
    case *Forall:
        if scopedSourceLowerQuantifierMarked(q){return false}
        _,t,known:=ScopedSourceReadQuantifierVectors(q)
        return known&&len(t.values)==0
    case *Exists:
        if scopedSourceLowerQuantifierMarked(q){return false}
        _,t,known:=ScopedSourceReadQuantifierVectors(q)
        return known&&len(t.values)==0
    }
    return false
}

// Actual nestedBoundVars = deepCollect(toSearch){ Quantification =>
// variables map(_.localVar) }.flatten. Child reductions complete first,
// then actual selected nested quantifier's variable Vector callbacks.
// The result is the original ordered List projection, not a Set.
func scopedSourceTriggerNestedBoundVars(n Node,active map[Node]bool)(*scopedSourceTriggerList[*LocalVar],bool){
    if !scopedSourceTriggerRelevantNode(n)||active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    var children []*LocalVar
    for _,child:=range Nodes.Subnodes(n){
        values,known:=scopedSourceTriggerNestedBoundVars(child,active)
        if !known{return nil,false}
        children=append(children,sourceTriggerListValues(values)...)
    }
    if q,ok:=n.(QuantifiedExp);ok{
        if ScopedSourceLibraryQuantifierMarked(q){
            fields,known:=sourceLibraryQuantifierFields(q);if !known{return nil,false}
            // Original selected nested current result List.map, after
            // all child reductions, then prepend/flatten.
            mapped,known:=sourceLibrarySeqMap(fields.vars,func(d *LocalVarDecl)(*LocalVar,bool){return d.LocalVar(),true})
            if !known||!sourceLibrarySeqForall(mapped,SourceLocalVarAdmitted){return nil,false}
            children=append(mapped.values(),children...)
            return sourceTriggerListFromBuilderValues(children),true
        }
        var declarations ScopedSourceQuantifierDeclVector
        if scopedSourceLowerQuantifierMarked(q){
            fields,known:=scopedSourceLowerQuantifierFields(q)
            if !known{return nil,false}
            declarations=fields.variables
        }else{
            var known bool
            declarations,_,known=ScopedSourceReadQuantifierVectors(q)
            if !known{return nil,false}
        }
        mapped,known:=scopedSourceMapQuantifierLocalVars(declarations)
        if !known{return nil,false}
        // deepCollect prepends the current selected result to already
        // computed child values; flatten visits actual lists in order.
        children=append(append([]*LocalVar(nil),mapped.values...),children...)
    }
    return sourceTriggerListFromBuilderValues(children),true
}

// Original Node.contains(target) stable identifier pattern, unlike
// proper hasSubnode it includes the original root. Source existsDefined
// visits pre-order and exits before child demand. Selected concrete
// non-LocalVar classes are disjoint from the LocalVar pattern.
func scopedSourceTriggerContainsLocal(root Node,target *LocalVar,active map[Node]bool)(bool,bool){
    if !scopedSourceTriggerRelevantNode(root)||target==nil||target.Self()!=target||active[root]{return false,false}
    active[root]=true
    defer delete(active,root)
    if found,ok:=root.(*LocalVar);ok{
        // Stable identifier pattern: actual target == matched value.
        same,known:=SourceLocalVarEqual(target,found)
        if !known||same{return same,known}
    }
    for _,child:=range Nodes.Subnodes(root){
        found,known:=scopedSourceTriggerContainsLocal(child,target,active)
        if !known||found{return found,known}
    }
    return false,true
}

// Actual TriggerGeneration.additionalRelevantVariables PF guard.
// The bound declaration LocalVar lazy attribute is demanded at its
// original position; exists then forall short-circuit in source order.
func scopedSourceTriggerLetRelevantGuard(node Node,relevant []*LocalVar,nested []*LocalVar)(bool,bool){
    x,ok:=node.(*Let)
    if !ok{return false,true}
    v,e,body:=x.Variable(),x.Exp(),x.Body()
    if !scopedSourceTriggerRelevantNode(v){return false,false}
    used,known:=scopedSourceTriggerContainsLocal(body,v.LocalVar(),make(map[Node]bool))
    if !known||!used{return used,known}
    any:=false
    for _,rv:=range relevant{
        found,known:=scopedSourceTriggerContainsLocal(e,rv,make(map[Node]bool))
        if !known{return false,false}
        if found{any=true;break}
    }
    if !any{return false,true}
    for _,rv:=range nested{
        found,known:=scopedSourceTriggerContainsLocal(e,rv,make(map[Node]bool))
        if !known{return false,false}
        if found{return false,true}
    }
    return true,true
}

func scopedSourceTriggerRelevantVisit(node Node,current *scopedSourceTriggerNeededVars,
    nested []*LocalVar,law *ScopedSourceTriggerLocalVarSeqLaw,active map[Node]bool)bool{
    if !scopedSourceTriggerRelevantNode(node)||active[node]{return false}
    active[node]=true
    defer delete(active,node)
    // Visitor.visit calls outer PF isDefinedAt then apply. The outer
    // guard invokes varFinder.isDefinedAt; its apply re-evaluates that
    // guard, then varFinder.apply re-evaluates the inner Let guard.
    matched,known:=scopedSourceTriggerLetRelevantGuard(node,current.values,nested)
    if !known{return false}
    if matched{
        matched,known=scopedSourceTriggerLetRelevantGuard(node,current.values,nested)
        if !known{return false}
        if !matched{panic(rt.NewMatchError(node))}
        matched,known=scopedSourceTriggerLetRelevantGuard(node,current.values,nested)
        if !known{return false}
        if !matched{panic(rt.NewMatchError(node))}
        // Actual Seq(v.localVar) singleton appended to current Vector,
        // then its strict distinct result; source varFinder is rebound
        // to the new current values for the next original node.
        v:=node.(*Let).Variable().LocalVar()
        if v==nil||v.Self()!=v||len(current.values)>=32{return false}
        combined:=append(append([]*LocalVar(nil),current.values...),v)
        receiver:=*current
        if current.lowerMarked{
            list:=sourceTriggerListCons(v,nil)
            joined,known:=sourcewritervec.AppendIterableResult(current.lower,sourceTriggerListValues(list))
            if !known{return false}
            receiver,known=scopedSourceTriggerNeededFromLower(joined)
            if !known{return false}
            combined=receiver.values
        }
        values,known:=law.DistinctVectorValues(combined)
        if !known{return false}
        *current,known=receiver.fresh(values)
        if !known{return false}
    }
    for _,child:=range Nodes.Subnodes(node){
        if !scopedSourceTriggerRelevantVisit(child,current,nested,law,active){return false}
    }
    return true
}

// Exact selected source discovery prefix after the original default
// generator receives mapped variable Vector and body. Original
// nestedBoundVars first, currentRelevantVars initialized to vs, visitor
// updates in pre-order, then allRelevantVars = (vs ++ current).distinct.
// No actual generator dispatch or shared counter demand at this point.
func scopedSourceDiscoverTriggerRelevant(p *scopedSourceQuantifierTriggerPrefix)(*scopedSourceTriggerList[*LocalVar],scopedSourceTriggerNeededVars,bool){
    if !p.bound(){return nil,scopedSourceTriggerNeededVars{},false}
    initial,known:=scopedSourceTriggerNeededFromMapped(p.vars)
    if !known{return nil,scopedSourceTriggerNeededVars{},false}
    nested,known:=scopedSourceTriggerNestedBoundVars(p.body,make(map[Node]bool))
    if !known{return nil,scopedSourceTriggerNeededVars{},false}
    current:=initial
    if !scopedSourceTriggerRelevantVisit(p.body,&current,sourceTriggerListValues(nested),p.sequence,make(map[Node]bool)){
        return nil,scopedSourceTriggerNeededVars{},false
    }
    if len(initial.values)+len(current.values)>32{return nil,scopedSourceTriggerNeededVars{},false}
    combined:=append(append([]*LocalVar(nil),initial.values...),current.values...)
    receiver:=initial
    if initial.lowerMarked{
        if !current.lowerMarked{return nil,scopedSourceTriggerNeededVars{},false}
        joined,known:=sourcewritervec.Concat(initial.lower,current.lower)
        if !known{return nil,scopedSourceTriggerNeededVars{},false}
        receiver,known=scopedSourceTriggerNeededFromLower(joined)
        if !known{return nil,scopedSourceTriggerNeededVars{},false}
        combined=receiver.values
    }
    relevant,known:=p.sequence.DistinctVectorValues(combined)
    if !known{return nil,scopedSourceTriggerNeededVars{},false}
    result,known:=receiver.fresh(relevant)
    return nested,result,known
}
