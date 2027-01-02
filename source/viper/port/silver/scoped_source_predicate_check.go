// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala365–393, Strategy.scala187,943–1010 actual final
// SlimVisitor source first-list child traversal (not Nodes traversal).
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourcePredicateWandVisitor struct{
    errors *scopedSourceTriggerList[*ConsistencyError]
    active map[Node]bool
    onWand func(*MagicWand)
}
func sourcePredicateVisitVector[A Node](v sourcewritervec.SourceWriterEffectVector[A],visit func(Node)bool)bool{
    // Actual Iterable.map[Unit], retaining canonical/fresh result
    // occurrence even though original ignores result.
    _,known:=sourcewritervec.Map(v,func(n A)(struct{},bool){return struct{}{},visit(n)})
    return known
}
func sourcePredicateVisitList[A Node](v *scopedSourceTriggerList[A],visit func(Node)bool)bool{
    _,known:=sourceTriggerListMap(v,func(n A)(struct{},bool){return struct{}{},visit(n)})
    return known
}
func sourceWandVisitSeq[A Node](v SourceDomainSeq[A],visit func(Node)bool)bool{
    _,k:=sourceLibrarySeqMap(v,func(n A)(struct{},bool){return struct{}{},visit(n)});return k
}
func(v *sourcePredicateWandVisitor)visitOption(o sourceoption.Option[Exp])bool{
    if !o.Known(){return false}
    if o.IsDefined(){if !v.visit(o.Get()){return false};_=sourceoption.Some(struct{}{})}
    return true
}
func(v *sourcePredicateWandVisitor)visit(n Node)bool{
    if !sourcePureFunctionNodeOwned(n)||v.active[n]{return false}
    v.active[n]=true;defer delete(v.active,n)
    // Original noRecursion ListBuffer is empty; NoContext.addAncestor
    // is the identity. Total SlimVisitor wrapper guard/apply invokes
    // current callback before the original lazy children.
    if wand,match:=n.(*MagicWand);match{
        if v.onWand!=nil{v.onWand(wand)}else{v.errors=sourceTriggerListConcat(v.errors,sourceTriggerListCons(NewConsistencyError("Magic wands are not supported in predicates.",wand.Pos()),nil))}
    }
    // Default recursionFunc.lift returns None, allowed predicate
    // always true; source all-pass children List.filter retains the
    // original list; existing Children projection explicitly held.
    // Selected actual Function/library child products are admitted
    // only through their own immutable source fields and lazy slots.
    switch x:=n.(type){
    case *DecreasesTuple:
        o,k:=sourceDecreasesFields(x);if !k{return false};c:=x.Children()
        if len(c)!=2||!sourceDomainMetadataSlot(c[0],x.tupleExpressions,o.tuple)||!sourceDecreasesConditionSlot(o,c[1]){return false}
        return sourceWandVisitSeq(o.tuple,v.visit)&&v.visitOption(o.cond)
    case *DecreasesWildcard:
        if sourceGlobalWildcardKnown(x){
            c:=x.Children();if len(c)!=1{return false};cond,k:=c[0].(rt.Option[Exp]);if !k||!cond.IsEmpty(){return false}
            return v.visitOption(x.sourceGlobalWildcard.condition)
        }
        o,k:=sourceDecreasesFields(x);if !k{return false};c:=x.Children()
        if len(c)!=1||!sourceDecreasesConditionSlot(o,c[0]){return false};return v.visitOption(o.cond)
    case *DecreasesStar:if ScopedSourceDecreasesMarked(x){if _,known:=sourceDecreasesFields(x);!known{return false}};return len(x.Children())==0
    case *ForPerm:
        o,k:=sourceForPermReadChildren(x);if !k{return false}
        return sourceWandVisitSeq(SourceDomainSeqList(o.vars),v.visit)&&v.visit(o.resource)&&v.visit(o.body)
    case *Forall,*Exists:
        q:=n.(QuantifiedExp)
        if ScopedSourceLibraryQuantifierMarked(q){
            o,k:=sourceLibraryQuantifierReadChildren(q);if !k{return false}
            return sourceWandVisitSeq(o.vars,v.visit)&&sourceWandVisitSeq(o.triggers,v.visit)&&v.visit(o.body)
        }
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){
            a,k:=ScopedSourceFuncAppListArgs(x);if !k{return false};c:=x.Children()
            if len(c)!=2||!sourceParsedFixedSlotMatches(c[0],x.funcname)||!sourceProgramMetadataSlot(c[1],x.args,a){return false}
            _,k=sourcewriterlist.MapQualified(a,func(e Exp)(struct{},bool){return struct{}{},v.visit(e)});return k
        }
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){
            a,k:=sourcePredicateAccessListArgs(x);if !k{return false};c:=x.Children()
            if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.args2,a)||!sourceParsedFixedSlotMatches(c[1],x.predicateName){return false}
            _,k=sourcewriterlist.MapQualified(a,func(e Exp)(struct{},bool){return struct{}{},v.visit(e)});return k
        }
    }
    if !sourcePredicateCheckNodeAdmitted(n){return false}
    switch x:=n.(type){
    case *Forall,*Exists:
        f,known:=sourceQuantifiedProductReadChildren(n.(QuantifiedExp));if !known{return false}
        if !sourcePredicateVisitVector(f.variables.lower,v.visit){return false}
        if f.listMarked{
            if !sourcePredicateVisitList(f.list,v.visit){return false}
        }else if !sourcePredicateVisitVector(f.triggers.lower,v.visit){return false}
        return v.visit(f.body)
    case *Trigger:
        f,known:=scopedSourceTriggerProductReadChildren(x);if !known{return false}
        if f.libraryMarked{return sourceWandVisitSeq(SourceDomainSeqList(f.library),v.visit)}
        if f.listMarked{return sourcePredicateVisitList(f.list,v.visit)}
        return sourcePredicateVisitVector(f.vector,v.visit)
    case *FuncApp:
        _,a,known:=ScopedSourceFuncAppReadChildren(x);if !known||!a.lowerMarked{return false}
        return sourcePredicateVisitVector(a.lower,v.visit)
    case *DomainFuncApp:
        _,a,types,known:=ScopedSourceDomainAppReadChildren(x);if !known||!a.lowerMarked{return false}
        if !sourcePredicateVisitVector(a.lower,v.visit){return false}
        // Original map.map(visitTopDown(_,context)) returns Unit,
        // an empty generic Iterable List for the actual Map0 case.
        if !types.known(){return false};_=sourcewriterlist.Nil[struct{}]();return true
    case *PredicateAccess:
        a,_,known:=ScopedSourcePredicateAccessReadChildren(x);if !known||!a.lowerMarked{return false}
        return sourcePredicateVisitVector(a.lower,v.visit)
    case *FieldAccessPredicate,*PredicateAccessPredicate:
        loc,opt,known:=sourceAccessOptionChildren(n.(AccessPredicate));if !known{return false}
        if !v.visit(loc){return false}
        // Actual Some(visitTopDown(value,...)) creates fresh Some(Unit)
        // only after the child callback. None scalar fallback.
        if opt.IsDefined(){
            if !v.visit(opt.Get()){return false}
            _=sourceoption.Some(struct{}{})
        }
        return true
    default:
        children,known:=sourcePermissionFixedChildren(n);if !known{return false}
        for _,child:=range children{
            if node,ok:=child.(Node);ok&&!v.visit(node){return false}
        }
        return true
    }
}
func scopedSourcePredicateCheckResult(f ScopedSourcePredicateFields)(sourcewriterlist.List[*ConsistencyError],bool){return sourcePredicateCheckBody(f.Body)}
func sourcePredicateCheckBody(body sourceoption.Option[Exp])(sourcewriterlist.List[*ConsistencyError],bool){
    var no sourcewriterlist.List[*ConsistencyError]
    if !body.Known(){return no,false}
    first:=sourcewriterlist.Nil[*ConsistencyError]()
    if body.IsDefined(){
        contract,k:=sourceContractNonPostList(body.Get());if !k{return no,false}
        wildcard,k:=sourceContractWildcardUsage(body.Get(),false);if !k{return no,false}
        first=sourcewriterlist.Concat(contract,wildcard)
    }
    second:=sourcewriterlist.Nil[*ConsistencyError]()
    if body.IsDefined(){
        noOld,k:=sourceSelectedNoClass(body.Get(),func(n Node)bool{_,ok:=n.(*Old);return ok});if !k{return no,false}
        if !noOld{second=sourcewriterlist.Literal(NewConsistencyError("Predicates must not contain old expressions.",body.Get().Pos()))}
    }
    combined:=sourcewriterlist.Concat(first,second)
    third:=sourcewriterlist.Nil[*ConsistencyError]()
    if body.IsDefined(){
        noPerm,k:=sourceSelectedNoClass(body.Get(),func(n Node)bool{_,ok:=n.(*CurrentPerm);return ok});if !k{return no,false}
        noForPerm:=false
        if noPerm{noForPerm,k=sourceSelectedNoClass(body.Get(),func(n Node)bool{_,ok:=n.(*ForPerm);return ok});if !k{return no,false}}
        if !noPerm||!noForPerm{third=sourcewriterlist.Literal(NewConsistencyError("perm and forperm expressions are not allowed in predicate bodies",body.Get().Pos()))}
    }
    combined=sourcewriterlist.Concat(combined,third)
    errors:=sourcewriterlist.Nil[*ConsistencyError]()
    if body.IsDefined(){
       visitor:=&sourcePredicateWandVisitor{active:make(map[Node]bool),onWand:func(w *MagicWand){errors=sourcewriterlist.Concat(errors,sourcewriterlist.Literal(NewConsistencyError("Magic wands are not supported in predicates.",w.Pos())))}}
       if !visitor.visit(body.Get()){return no,false}
    }
    return sourcewriterlist.Concat(combined,errors),true
}
func scopedSourcePredicateCheck(x *Predicate)[]*ConsistencyError{
    f,known:=ScopedSourcePredicateFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate check owner"})}
    o:=x.sourcePredicate
    native,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        result,known:=scopedSourcePredicateCheckResult(f);if !known{return nil,false}
        o.check=result
        return result.Values(),true
    },func(native []*ConsistencyError)bool{return sourceProgramListMatches(o.check,native)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate check"})}
    return native
}
