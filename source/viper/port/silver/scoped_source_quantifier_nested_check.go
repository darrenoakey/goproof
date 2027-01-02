// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala615–622 actual selected checkNoNestedQuantsForQuantPermissions
// and Visitor.scala15–21,109–115 original preorder early return.
package silver

func sourceNestedQuantifierVisitAdmitted(n Node)bool{
    switch x:=n.(type){
    case *Forall:
        if ScopedSourceLibraryQuantifierMarked(x){_,known:=sourceLibraryQuantifierFields(x);return known}
        _,known:=scopedSourceLowerQuantifierFields(x);return known
    case *Exists:
        if ScopedSourceLibraryQuantifierMarked(x){_,known:=sourceLibraryQuantifierFields(x);return known}
        _,known:=scopedSourceLowerQuantifierFields(x);return known
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){_,known:=ScopedSourceFuncAppListArgs(x);return known}
        args,known:=ScopedSourceFuncAppArgs(x)
        return known&&args.lowerMarked
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){return scopedSourceDomainAppMapNKnown(x)}
        if scopedSourceDomainAppList1Marked(x){return scopedSourceDomainAppList1Known(x)}
        if scopedSourceDomainAppVec1Marked(x){return scopedSourceDomainAppVec1Known(x)}
        _,_,known:=ScopedSourceDomainAppFields(x);return known
    case *BackendType:return sourceBackendTypeKnown(x)
    case *DomainType:
        if ScopedSourceListDomainTypeMarked(x){return scopedSourceListDomainTypeKnown(x)}
        if ScopedSourceEmptyDomainTypeMarked(x){return scopedSourceEmptyDomainTypeKnown(x)}
        if ScopedSourceVectorDomainTypeMarked(x){return scopedSourceVectorDomainTypeKnown(x)}
        return scopedSourceDomainTypeKnown(x)
    case *PredicateAccess:
        _,known:=ScopedSourcePredicateAccessArgs(x);return known
    case *BackendFuncApp:
        _,known:=sourceBackendAppFields(x);return known
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
        _,known:=sourceExplicitCollectionFields(n.(Exp));return known
    case *EmptySeq,*EmptySet,*EmptyMultiset,*EmptyMap:
        return sourcePureFunctionNodeOwned(n)
    case *RangeSeq,*SeqAppend,*SeqIndex,*SeqTake,*SeqDrop,*SeqContains,*SeqUpdate,*SeqLength,
         *AnySetUnion,*AnySetIntersection,*AnySetSubset,*AnySetMinus,*AnySetContains,*AnySetCardinality,
         *Maplet,*MapUpdate,*MapLookup,*MapContains,*MapCardinality,*MapDomain,*MapRange:
        _,_,known:=ScopedSourceGoCallFixedCollectionGetters(n.(Exp));return known
    case *MagicWand,*Unfolding,*Applying:
        return sourcePureFunctionNodeOwned(n)
    }
    return scopedSourceTriggerRelevantNode(n)||scopedSourceOutlineLabelNode(n)
}
func sourceNestedQuantifierExists(n Node,active map[Node]bool)(bool,bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false,false}
    // The original existsDefined PF matches the current node PRIOR
    // to demanding any Nodes.subnodes of it.
    if x,match:=n.(*Forall);match{
        if ScopedSourceLibraryQuantifierMarked(x){_,known:=sourceLibraryQuantifierFields(x);return known,known}
        _,known:=scopedSourceLowerQuantifierFields(x)
        return known,known
    }
    if !sourceNestedQuantifierVisitAdmitted(n){return false,false}
    active[n]=true
    defer delete(active,n)
    for _,child:=range Nodes.Subnodes(n){
        yes,known:=sourceNestedQuantifierExists(child,active)
        if !known||yes{return yes,known}
    }
    return false,true
}
func sourceNestedQuantifierCheckResult(q *Forall)(*scopedSourceTriggerList[*ConsistencyError],bool){
    matched,known:=sourceQuantifiedPermissionMatch(q)
    if !known{return nil,false}
    if matched.IsEmpty(){return nil,true}
    condition:=matched.Get().condition
    nested,known:=sourceNestedQuantifierExists(condition,make(map[Node]bool))
    if !known{return nil,false}
    if !nested{return nil,true}
    pure,known:=sourceQuantifiedPure(condition)
    if !known{return nil,false}
    if pure{return nil,true}
    return sourceTriggerListCons(NewConsistencyError("Nested quantifiers are not allowed for quantified permissions.",condition.Pos()),nil),true
}
func sourceNestedQuantifierCheck(q *Forall)(*scopedSourceTriggerList[*ConsistencyError],bool){
    if ScopedSourceLibraryQuantifierMarked(q){if _,known:=sourceLibraryQuantifierFields(q);!known{return nil,false}}else if _,known:=scopedSourceLowerQuantifierFields(q);!known{return nil,false}
    native,known:=q.checkNoNestedQuantsForQuantPermissions.GetQualified(func()([]*ConsistencyError,bool){
        result,known:=sourceNestedQuantifierCheckResult(q)
        if !known{return nil,false}
        q.sourceNestedQuantifierCheck=result
        q.sourceNestedQuantifierCheckKnown=true
        return sourceTriggerListValues(result),true
    },func(native []*ConsistencyError)bool{
        if !q.sourceNestedQuantifierCheckKnown{return false}
        values:=sourceTriggerListValues(q.sourceNestedQuantifierCheck)
        if len(native)!=len(values){return false}
        for i,v:=range values{if native[i]!=v{return false}}
        return true
    })
    if !known{return nil,false}
    // Native slice projection is not a source List owner.
    _=native
    return q.sourceNestedQuantifierCheck,true
}
