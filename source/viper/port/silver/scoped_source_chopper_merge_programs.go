// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala364–438 mergePrograms.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp")
type sourceChopperZipEntry[A any]struct{program sourcewriterlist.List[*sourceChopperScored[A]];index int}
type sourceChopperMergeEntry[A any]struct{index int;program sourcewriterlist.List[*sourceChopperScored[A]]}
type sourceChopperMergeInit[A any]struct{entry *sourceChopperMergeEntry[A];result *sourceChopperPenaltyMerge[A]}
type sourceChopperMergeIndices struct{left,right int}
type sourceChopperQueueEntry[A any]struct{penalty int32;indices *sourceChopperMergeIndices;rep sourcewriterlist.List[*sourceChopperScored[A]]}
func sourceNewChopperQueueEntry[A any](l,r int,p *sourceChopperPenaltyMerge[A])*sourceChopperQueueEntry[A]{
 return &sourceChopperQueueEntry[A]{p.penalty,&sourceChopperMergeIndices{l,r},p.merged}
}
func sourceChopperMergePrograms[A any](programs sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]],bound sourceoption.Option[int],penalty *sourceChopperPenalty[A],order *sourceChopperOrdering[A])(sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]],bool){
 var no sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]]
 if !programs.Known()||programs.Len()>1024||!bound.Known()||!sourceChopperPenaltyKnown(penalty)||order==nil||order.self!=order||order.compare==nil{return no,false}
 // Original start = programs.map(_.map(c => (c, penalty.penalty(c)))).
 start,k:=sourcewritervec.Map(programs,func(p sourcewriterlist.List[A])(sourcewriterlist.List[*sourceChopperScored[A]],bool){
    return sourcewriterlist.MapQualified(p,func(c A)(*sourceChopperScored[A],bool){
       score,k:=penalty.penalty(c);if !k{return nil,false};return sourceNewChopperScored(c,score),true
    })
 });if !k{return no,false}
 // Original start.zipWithIndex then independent map swapping pair.
 index:=int32(0)
 zipped,k:=sourcewritervec.Map(start,func(p sourcewriterlist.List[*sourceChopperScored[A]])(*sourceChopperZipEntry[A],bool){
    pair:=&sourceChopperZipEntry[A]{p,int(index)};index++;return pair,true
 });if !k{return no,false}
 entries,k:=sourcewritervec.Map(zipped,func(p *sourceChopperZipEntry[A])(*sourceChopperMergeEntry[A],bool){return &sourceChopperMergeEntry[A]{p.index,p.program},true});if !k{return no,false}
 keys,k:=scalachamp.NewOps(sourceChopperIntHash,sourceChopperIntEq,sourceChopperIntEq);if !k{return no,false}
 // Actual mutable.Map(entries:_*) delegates HashMap.from knownSize.
 sets,k:=scalachamp.NewSourceKnownSizeMutableMap[int,sourcewriterlist.List[*sourceChopperScored[A]]](keys,entries.Len());if !k{return no,false}
 for i:=0;i<entries.Len();i++{e:=entries.At(i);if !sets.AddOne(e.index,e.program){return no,false}}
 counter:=int32(entries.Len())
 isAlive:=func(p *sourceChopperMergeIndices)(bool,bool){
    left,k:=sets.Contains(p.left);if !k||!left{return left,k}
    return sets.Contains(p.right)
 }
 // Original nested Vector comprehension. Complete each inner
 // withFilter/map of value definition before final inner map, then
 // consume completed inner Vector into outer flatMap builder.
 var initValues []*sourceChopperQueueEntry[A]
 for i:=0;i<entries.Len();i++{
    a:=entries.At(i);var intermediate []*sourceChopperMergeInit[A]
    for j:=0;j<entries.Len();j++{
       b:=entries.At(j)
       if a.index<b.index{
          p,k:=sourceChopperPenaltyAndMerge(a.program,b.program,penalty,order);if !k{return no,false}
          intermediate=append(intermediate,&sourceChopperMergeInit[A]{b,p})
       }
    }
    stage,k:=sourcewritervec.BuildFrom(entries,intermediate);if !k{return no,false}
    inner,k:=sourcewritervec.Map(stage,func(v *sourceChopperMergeInit[A])(*sourceChopperQueueEntry[A],bool){return sourceNewChopperQueueEntry(a.index,v.entry.index,v.result),true});if !k{return no,false}
    for j:=0;j<inner.Len();j++{initValues=append(initValues,inner.At(j))}
 }
 init,k:=sourcewritervec.BuildFrom(entries,initValues);if !k{return no,false}
 // Original fresh Ordering.by(-_._1); Scala signed Int negation
 // including MinValue wrap. lt and gteq use separate original guards.
 queueOrder,k:=sourceNewChopperHeapOrder(
    func(a,b *sourceChopperQueueEntry[A])(bool,bool){return -a.penalty < -b.penalty,true},
    func(a,b *sourceChopperQueueEntry[A])(bool,bool){return -a.penalty >= -b.penalty,true},
 );if !k{return no,false}
 queue,k:=sourceChopperPriorityQueueFrom(init,queueOrder);if !k{return no,false}
 canMerge:=func(p *sourceChopperQueueEntry[A])(bool,bool){
    if p.penalty<=0{return true,true}
    if bound.IsEmpty(){return false,true}
    b:=bound.Get()
    n,k:=sets.Len();return n>b,k
 }
 for queue.resarr.size>1{
    head,k:=queue.head();if !k{return no,false}
    run,k:=canMerge(head);if !k{return no,false};if !run{break}
    x,k:=queue.dequeue();if !k{return no,false}
    for{
       alive,k:=isAlive(x.indices);if !k{return no,false}
       if alive||queue.resarr.size<=1{break}
       x,k=queue.dequeue();if !k{return no,false}
    }
    alive,k:=isAlive(x.indices);if !k{return no,false}
    if alive{
       run,k:=canMerge(x);if !k{return no,false}
       if run{
          lIdx,rIdx,newRep:=x.indices.left,x.indices.right,x.rep
          if _,k:=sets.Remove(lIdx);!k{return no,false}
          if _,k:=sets.Remove(rIdx);!k{return no,false}
          newIdx:=int(counter);counter++
          // Original mutable Map.foreach pair allocation before callback.
          if !sets.ForEachPair(func(p *scalachamp.SourceMutableMapPair[int,sourcewriterlist.List[*sourceChopperScored[A]]])bool{
             idx,rep:=p.Key(),p.Value()
             merged,k:=sourceChopperPenaltyAndMerge(rep,newRep,penalty,order);if !k{return false}
             return queue.enqueueOne(sourceNewChopperQueueEntry(idx,newIdx,merged))
          }){return no,false}
          if _,k:=sets.Put(newIdx,newRep);!k{return no,false}
       }
    }
 }
 // Original sets.values.map(_.map(_._1)).toVector. Values
 // AbstractIterable creates Map view then factory immutable Iterable/List.
 view,k:=sets.ValuesView();if !k{return no,false}
 mappedView:=&struct{values *scalachamp.SourceMutableMapValues[int,sourcewriterlist.List[*sourceChopperScored[A]]]}{view}
 n,k:=mappedView.values.KnownSize();if !k{return no,false}
 mapped:=sourcewriterlist.Nil[sourcewriterlist.List[A]]()
 if n!=0{
    it,k:=mappedView.values.Iterator();if !k{return no,false}
    mapped,k=sourcewriterlist.FromIteratorQualified(func()(sourcewriterlist.List[A],bool,bool){
       var no sourcewriterlist.List[A]
       rep,more,k:=it.Next();if !k||!more{return no,more,k}
       p,k:=sourcewriterlist.MapQualified(rep,func(x *sourceChopperScored[A])(A,bool){var no A;if x==nil||x.self!=x{return no,false};return x.node,true})
       return p,k,k
    });if !k{return no,false}
 }
 // Original List.toVector (logical result owner).
 var out []sourcewriterlist.List[A]
 mapped.Each(func(p sourcewriterlist.List[A]){out=append(out,p)})
 return sourcewritervec.BuildFrom(programs,out)
}
