// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala214–234 actual source wildcard usage.
// Visitor173–178 shallowCollect and Ast68–76 Node.iterator.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceContractWildcardShallow(n Node,active map[Node]bool)(SourceDomainSeq[*WildcardPerm],bool){
 var no SourceDomainSeq[*WildcardPerm]
 if !sourcePureFunctionNodeOwned(n)||active[n]{return no,false}
 active[n]=true;defer delete(active,n)
 // Original PF.lift then Option.fold: matching Some immediately
 // returns Seq(w), otherwise independent strict subnode flatMap.
 if w,ok:=n.(*WildcardPerm);ok{found:=sourceoption.Some(w);return SourceDomainSeqList(sourcewriterlist.Literal(found.Get())),true}
 _=sourceoption.None[*WildcardPerm]()
 rec:=func(c Node)(SourceDomainSeq[*WildcardPerm],bool){return sourceContractWildcardShallow(c,active)}
 if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    r,k:=sourceLegacyVisitorFlatMap(terms,func(e Exp)(SourceDomainSeq[*WildcardPerm],bool){return rec(e)})
    return SourceDomainSeqList(r),k
 }
 if x,ok:=sourceOutlineVisitorMarked(n);ok{v,k:=sourceOutlineVisitorFlatMap(x,rec);return SourceDomainSeqVector(v),k}
 children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
 if children.list.Known(){
    r,k:=sourcewriterlist.FlatMapSeq(children.list,func(c Node)(sourcewriterlist.List[*WildcardPerm],sourcewritervec.SourceWriterEffectVector[*WildcardPerm],bool){v,k:=rec(c);return v.list,v.vector,k&&v.known()})
    return SourceDomainSeqList(r),k
 }
 var values []*WildcardPerm
 for i:=0;i<children.vector.Len();i++{
    v,k:=rec(children.vector.At(i));if !k||!v.known(){return no,false}
    if v.list.Known(){v.list.Each(func(w *WildcardPerm){values=append(values,w)})}else{for j:=0;j<v.vector.Len();j++{values=append(values,v.vector.At(j))}}
 }
 r,k:=sourcewritervec.BuildFrom(children.vector,values);return SourceDomainSeqVector(r),k
}
func sourceContractWildcardValidUse(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 roots:=sourcewriterlist.Literal[Node](e)
 found,k:=sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[*WildcardPerm],sourcewritervec.SourceWriterEffectVector[*WildcardPerm],bool){v,k:=sourceContractWildcardShallow(n,make(map[Node]bool));return v.list,v.vector,k&&v.known()})
 if !k{return no,false}
 if !found.IsEmpty(){
    if _,direct:=e.(*WildcardPerm);!direct{return sourcewriterlist.Literal(NewConsistencyError("Wildcard occurs inside compound expression (should only occur directly in an accessibility predicate).",e.Pos())),true}
 }
 return sourcewriterlist.Nil[*ConsistencyError](),true
}
func sourceContractWildcardUsage(n Node,inFunction bool)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !Consistency.respectFunctionPrePermAmounts&&inFunction{return sourcewriterlist.Nil[*ConsistencyError](),true}
 // Actual Node.iterator builds the whole preorder Queue before
 // the independent immutable Iterable.collect result.
 iterator,k:=sourceProgramIterator(n);if !k{return no,false}
 collected,k:=sourcewriterlist.FromIteratorQualified(func()(sourcewriterlist.List[*ConsistencyError],bool,bool){
    for{
       node,more,k:=iterator.next();if !k||!more{return no,more,k}
       var a AccessPredicate
       switch x:=node.(type){case *FieldAccessPredicate:a=x;case *PredicateAccessPredicate:a=x;default:continue}
       prm,k:=ScopedSourceAccessPermissionOption(a);if !k{return no,false,false}
       if prm.IsEmpty(){continue}
       v,k:=sourceContractWildcardValidUse(prm.Get());return v,k,k
    }
 });if !k{return no,false}
 // Original flatten then toSeq: immutable Iterable factory is List,
 // so the final toSeq retains this actual strict flatten result.
 return sourcewriterlist.FlatMapSeq(collected,func(v sourcewriterlist.List[*ConsistencyError])(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},v.Known()})
}
