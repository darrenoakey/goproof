// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// TerminationPlugin.scala249–252 actual source decreases-clause shallowCollect.
// Visitor173–178 shallowCollect and Ast68–76 Node.iterator.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationShallow[R any](n Node,lift func(Node)(sourceoption.Option[R],bool),active map[Node]bool)(SourceDomainSeq[R],bool){
 var no SourceDomainSeq[R]
 if !sourcePureFunctionNodeOwned(n)||active[n]||lift==nil{return no,false}
 active[n]=true;defer delete(active,n)
 // Original PF.lift then Option.fold: matching Some immediately
 // returns Seq(w), otherwise independent strict subnode flatMap.
 found,k:=lift(n);if !k||!found.Known(){return no,false};if found.IsDefined(){return SourceDomainSeqList(sourcewriterlist.Literal(found.Get())),true}
 rec:=func(c Node)(SourceDomainSeq[R],bool){return sourceTerminationShallow(c,lift,active)}
 if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    r,k:=sourceLegacyVisitorFlatMap(terms,func(e Exp)(SourceDomainSeq[R],bool){return rec(e)})
    return SourceDomainSeqList(r),k
 }
 if x,ok:=sourceOutlineVisitorMarked(n);ok{v,k:=sourceOutlineVisitorFlatMap(x,rec);return SourceDomainSeqVector(v),k}
 children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
 if children.list.Known(){
    r,k:=sourcewriterlist.FlatMapSeq(children.list,func(c Node)(sourcewriterlist.List[R],sourcewritervec.SourceWriterEffectVector[R],bool){v,k:=rec(c);return v.list,v.vector,k&&v.known()})
    return SourceDomainSeqList(r),k
 }
 var values []R
 for i:=0;i<children.vector.Len();i++{
    v,k:=rec(children.vector.At(i));if !k||!v.known(){return no,false}
    if v.list.Known(){v.list.Each(func(w R){values=append(values,w)})}else{for j:=0;j<v.vector.Len();j++{values=append(values,v.vector.At(j))}}
 }
 r,k:=sourcewritervec.BuildFrom(children.vector,values);return SourceDomainSeqVector(r),k
}

func sourceTerminationDecreasesShallow(n Node,active map[Node]bool)(SourceDomainSeq[DecreasesClause],bool){
 return sourceTerminationShallow(n,func(n Node)(sourceoption.Option[DecreasesClause],bool){
   if w,ok:=n.(DecreasesClause);ok{if !sourceTerminationDecreasesKnown(w){return sourceoption.Option[DecreasesClause]{},false};return sourceoption.Some(w),true}
   return sourceoption.None[DecreasesClause](),true
 },active)
}

func sourceTerminationDecreasesKnown(d DecreasesClause)bool{
 if w,ok:=d.(*DecreasesWildcard);ok&&sourceGlobalWildcardKnown(w){return true}
 _,known:=sourceDecreasesFields(d);return known
}
func sourceTerminationHasDecreases(f *Function)(bool,bool){
 fields,known:=sourceFunctionContractFieldsOf(f);if !known{return false,false}
 all,known:=sourceDomainConcat(fields.pres,fields.posts);if !known{return false,false}
 collect:=func(e Exp)(bool,bool){
   roots:=sourcewriterlist.Literal[Node](e)
   found,known:=sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[DecreasesClause],sourcewritervec.SourceWriterEffectVector[DecreasesClause],bool){
      v,k:=sourceTerminationDecreasesShallow(n,make(map[Node]bool));return v.list,v.vector,k&&v.known()
   })
   if !known{return false,false};return !found.IsEmpty(),true
 }
 if all.list.Known(){
    for rem:=all.list;!rem.IsEmpty();rem=sourcewriterlist.DropOne(rem){yes,k:=collect(sourcewriterlist.Head(rem));if !k||yes{return yes,k}}
 }else{for i:=0;i<all.vector.Len();i++{yes,k:=collect(all.vector.At(i));if !k||yes{return yes,k}}}
 return false,true
}
