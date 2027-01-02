// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// ParseAst.scala1159 actual for-comprehension outer.flatMap,
// independently demanded inner.map, then flatten.toList.distinct.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourcePLetSeq[A any] struct{list sourcewriterlist.List[A];deque *sourceParserDeque[A]}
func(s sourcePLetSeq[A])known()bool{return s.list.Known()&&s.deque==nil||!s.list.Known()&&s.deque!=nil&&s.deque.known()}
func sourcePLetSubSeq(s sourceParserSubSeq)sourcePLetSeq[PTypeSubstitution]{return sourcePLetSeq[PTypeSubstitution]{s.list,s.deque}}
type sourcePLetIterator[A any] struct{seq sourcePLetSeq[A];index int}
func(i *sourcePLetIterator[A])next()(A,bool,bool){
 var no A
 if !i.seq.known(){return no,false,false}
 if i.seq.list.Known(){
    if i.seq.list.IsEmpty(){return no,false,true}
    v:=sourcewriterlist.Head(i.seq.list);i.seq.list=sourcewriterlist.DropOne(i.seq.list);return v,true,true
 }
 if i.index>=i.seq.deque.length(){return no,false,true}
 v:=i.seq.deque.at(i.index);i.index++;return v,true,true
}
func sourcePLetMap[A,B any](s sourcePLetSeq[A],f func(A)(B,bool))(sourcePLetSeq[B],bool){
 var no sourcePLetSeq[B]
 if !s.known()||f==nil{return no,false}
 if s.list.Known(){v,k:=sourcewriterlist.MapQualified(s.list,f);return sourcePLetSeq[B]{list:v},k}
 v,k:=sourceParserDequeMap(s.deque,f);return sourcePLetSeq[B]{deque:v},k
}
func sourcePLetBuildLike[A,B any](s sourcePLetSeq[A],next func()(B,bool,bool))(sourcePLetSeq[B],bool){
 var no sourcePLetSeq[B]
 if !s.known()||next==nil{return no,false}
 if s.list.Known(){v,k:=sourcewriterlist.FromIteratorQualified(next);return sourcePLetSeq[B]{list:v},k}
 out:=sourceNewParserDeque[B]()
 for {v,found,k:=next();if !k{return no,false};if !found{return sourcePLetSeq[B]{deque:out},true};if !out.append(v){return no,false}}
}
func sourcePLetFlatMap[A,B any](outer sourcePLetSeq[A],f func(A)(sourcePLetSeq[B],bool))(sourcePLetSeq[B],bool){
 var no sourcePLetSeq[B]
 if !outer.known()||f==nil{return no,false}
 top:=&sourcePLetIterator[A]{seq:outer}
 var current *sourcePLetIterator[B]
 return sourcePLetBuildLike(outer,func()(B,bool,bool){
    var zero B
    for {
       if current!=nil{v,found,k:=current.next();if !k||found{return v,found,k};current=nil}
       a,found,k:=top.next();if !k||!found{return zero,found,k}
       // Original full inner map callback before outer builder
       // traverses returned original collection.
       inner,k:=f(a);if !k||!inner.known(){return zero,false,false}
       current=&sourcePLetIterator[B]{seq:inner}
    }
 })
}
func sourcePLetFlatten(s sourcePLetSeq[sourceoption.Option[PTypeSubstitution]])(sourcePLetSeq[PTypeSubstitution],bool){
 it:=&sourcePLetIterator[sourceoption.Option[PTypeSubstitution]]{seq:s}
 // Actual Seq.flatten Option IterableOnce: None yields no element,
 // Some yields its exact existing substitution, no fabricated List.
 return sourcePLetBuildLike(s,func()(PTypeSubstitution,bool,bool){
    for{
       v,found,k:=it.next();if !k||!found{return nil,found,k}
       if !v.Known(){return nil,false,false}
       if v.IsDefined(){return v.Get(),true,true}
    }
 })
}
func sourcePLetSubstitutions(x *PLet)(sourcewriterlist.List[PTypeSubstitution],bool){
 var no sourcewriterlist.List[PTypeSubstitution]
 if _,k:=sourcePLetFields(x);!k{return no,false}
 first,k:=sourceParserExpressionSubSeq(x.NestedScope().Body());if !k{return no,false}
 mapped,k:=sourcePLetFlatMap(sourcePLetSubSeq(first),func(ts1 PTypeSubstitution)(sourcePLetSeq[sourceoption.Option[PTypeSubstitution]],bool){
    // Independently re-demand inner substitution receiver for every
    // original outer ts1 occurrence.
    second,k:=sourceParserExpressionSubSeq(x.Exp().Inner());if !k{return sourcePLetSeq[sourceoption.Option[PTypeSubstitution]]{},false}
    return sourcePLetMap(sourcePLetSubSeq(second),func(ts2 PTypeSubstitution)(sourceoption.Option[PTypeSubstitution],bool){
       v,k:=sourceParserSubstitutionTimes(ts1,ts2);if !k{return sourceoption.Option[PTypeSubstitution]{},false}
       return v.toOption()
    })
 });if !k{return no,false}
 flat,k:=sourcePLetFlatten(mapped);if !k{return no,false}
 var list sourcewriterlist.List[PTypeSubstitution]
 if flat.list.Known(){list=flat.list}else{list,k=flat.deque.toList();if !k{return no,false}}
 return sourceParserDistinctSubstitutions(list)
}
