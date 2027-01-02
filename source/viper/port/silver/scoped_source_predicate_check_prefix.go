// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Consistency.scala76–88,203–232, Ast.scala53–76,
// Visitor.scala15–21,109–115,168–177. Selected source Nodes traversal.
package silver
import(
    "fmt"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
func sourcePredicateCheckNodeAdmitted(n Node)bool{
    if !sourcePermissionNodeProductAdmitted(n){return false}
    switch x:=n.(type){
    case *FieldAccessPredicate:
        return ScopedSourceAccessPermissionMarked(x)
    case *PredicateAccessPredicate:
        return ScopedSourceAccessPermissionMarked(x)
    case *PredicateAccess:
        a,known:=ScopedSourcePredicateAccessArgs(x);return known&&a.lowerMarked
    case *FuncApp:
        a,known:=ScopedSourceFuncAppArgs(x);return known&&a.lowerMarked
    }
    return true
}
// Visitor.existsDefined: original predicate on current node before any
// subnode demand, with the whole traversal terminated on first match.
func sourcePredicateExists(n Node,match func(Node)bool,active map[Node]bool)(bool,bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false,false}
    if match(n){return true,true}
    if !sourcePredicateCheckNodeAdmitted(n){return false,false}
    active[n]=true;defer delete(active,n)
    for _,child:=range Nodes.Subnodes(n){
        yes,known:=sourcePredicateExists(child,match,active)
        if !known||yes{return yes,known}
    }
    return false,true
}
func sourcePredicateNonPostContract(e Exp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    valid,known:=sourceQuantifiedBoolSubtype(e);if !known{return nil,false}
    var first *scopedSourceTriggerList[*ConsistencyError]
    if !valid{
        message:=fmt.Sprintf("Contract %s: %s must be boolean.",rt.Str(e),rt.Str(e.Typ()))
        first=sourceTriggerListCons(NewConsistencyError(message,e.Pos()),nil)
    }
    has,known:=sourcePredicateExists(e,func(n Node)bool{_,yes:=n.(*Result);return yes},make(map[Node]bool));if !known{return nil,false}
    var second *scopedSourceTriggerList[*ConsistencyError]
    if has{second=sourceTriggerListCons(NewConsistencyError("Result variables are only allowed in postconditions of functions.",e.Pos()),nil)}
    return sourceTriggerListConcat(first,second),true
}
func sourcePredicateWildcardShallow(n Node,active map[Node]bool)(*scopedSourceTriggerList[*WildcardPerm],bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]{return nil,false}
    // Actual shallowCollect lift yields Some on matching node and does
    // not descend. None evaluates the by-name recursive fold default.
    if w,match:=n.(*WildcardPerm);match{
        found:=sourceoption.Some(w)
        return sourceTriggerListCons(found.Get(),nil),true
    }
    _=sourceoption.None[*WildcardPerm]()
    if !sourcePredicateCheckNodeAdmitted(n){return nil,false}
    active[n]=true;defer delete(active,n)
    var out *scopedSourceTriggerList[*WildcardPerm]
    for _,child:=range Nodes.Subnodes(n){
        sub,known:=sourcePredicateWildcardShallow(child,active);if !known{return nil,false}
        out=sourceTriggerListConcat(out,sub)
    }
    return out,true
}
func sourcePredicateValidWildcardUse(e Exp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    found,known:=sourcePredicateWildcardShallow(e,make(map[Node]bool));if !known{return nil,false}
    if found==nil{return nil,true}
    if _,direct:=e.(*WildcardPerm);direct{return nil,true}
    return sourceTriggerListCons(NewConsistencyError("Wildcard occurs inside compound expression (should only occur directly in an accessibility predicate).",e.Pos()),nil),true
}
// Original Node.iterator first fills a mutable Queue in preorder.
// Retain the complete ordered queue projection before any collect PF
// callback; physical JVM Queue backing is not certified here.
type sourcePredicateNodeQueue struct{values []Node}
func sourcePredicateQueueVisit(q *sourcePredicateNodeQueue,n Node,active map[Node]bool)bool{
    if !sourcePredicateCheckNodeAdmitted(n)||active[n]{return false}
    active[n]=true;defer delete(active,n)
    q.values=append(q.values,n)
    for _,child:=range Nodes.Subnodes(n){if !sourcePredicateQueueVisit(q,child,active){return false}}
    return true
}
func sourcePredicateWildcardUsage(e Exp,inFunction bool)(*scopedSourceTriggerList[*ConsistencyError],bool){
    // Original inFunction=false, so respectFunctionPrePermAmounts
    // setting cannot skip this visitor. The Node.iterator Queue is
    // completely materialized before Iterable.collect calls the PF.
    if !Consistency.respectFunctionPrePermAmounts&&inFunction{return nil,true}
    q:=&sourcePredicateNodeQueue{}
    if !sourcePredicateQueueVisit(q,e,make(map[Node]bool)){return nil,false}
    var collected []*scopedSourceTriggerList[*ConsistencyError]
    for _,n:=range q.values{
        var a AccessPredicate
        switch x:=n.(type){case *FieldAccessPredicate:a=x;case *PredicateAccessPredicate:a=x;default:continue}
        option,known:=ScopedSourceAccessPermissionOption(a);if !known{return nil,false}
        if option.IsEmpty(){continue}
        errors,known:=sourcePredicateValidWildcardUse(option.Get());if !known{return nil,false}
        collected=append(collected,errors)
    }
    // Original entire collect completed before flatten.toSeq.
    outer:=sourceTriggerListFromBuilderValues(collected)
    var out *scopedSourceTriggerList[*ConsistencyError]
    for cell:=outer;cell!=nil;cell=cell.tail{out=sourceTriggerListConcat(out,cell.head)}
    return out,true
}
