// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// CfgSimplifier.scala selected actual one-block/no-edge prune and
// simplify; LoopDetector.augment same selected traversal, not identity.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")

type sourceCfgOneBlockTraversalWitness struct{
 self *sourceCfgOneBlockTraversalWitness
 cfg *sourceSilverCfgWitness
 module func(string)bool
 emptyVarargs func(string)bool
 seqEmpty func()bool
 edgeHash func(SilverEdge)(uint32,bool)
 edgeEqual func(SilverEdge,SilverEdge)(bool,bool)
}
func(w *sourceCfgOneBlockTraversalWitness)known(x *SilverCfg)bool{return w!=nil&&w.self==w&&sourceSilverCfgKnown(x)&&x.sourceCfg.w==w.cfg&&w.module!=nil&&w.emptyVarargs!=nil&&w.seqEmpty!=nil&&w.edgeHash!=nil&&w.edgeEqual!=nil}
func sourceCfgQueueEmpty[A any](w *sourceCfgOneBlockTraversalWitness)(*sourceParserDeque[A],bool){
 if !w.module("Queue")||!w.emptyVarargs("Queue"){return nil,false}
 q:=sourceNewParserDeque[A]()
 // Original Queue.from(empty varargs) -> empty and generic addAll
 // of canonical Nil iterator, no element callback.
 it,k:=sourcewriterlist.NewSourceListIterator(sourcewriterlist.Nil[A]());if !k{return nil,false}
 more,k:=it.HasNext();if !k||more{return nil,false}
 return q,q.known()
}
func sourceCfgLinkedEmpty[A any](w *sourceCfgOneBlockTraversalWitness,hash func(A)(uint32,bool),equal func(A,A)(bool,bool))(*sourceQuantifiedLinkedSet[A],bool){
 if !w.module("LinkedHashSet")||!w.emptyVarargs("LinkedHashSet"){return nil,false}
 s,k:=sourceNewQuantifiedLinkedSet(hash,equal);if !k{return nil,false}
 // Original zero sizeHint and actual empty suffix iterator.
 it,k:=sourcewriterlist.NewSourceListIterator(sourcewriterlist.Nil[A]());if !k{return nil,false};more,k:=it.HasNext();if !k||more{return nil,false}
 return s,true
}
func sourceCfgLinkedContains[A any](s *sourceQuantifiedLinkedSet[A],v A)(bool,bool){
 if !s.known(){return false,false}
 h,k:=s.hash(v);if !k{return false,false};improved:=int32(h^(h>>16))
 n:=s.table[int(improved)&(len(s.table)-1)]
 for n!=nil&&n.hash<=improved{if n.hash==improved{same,k:=s.equal(v,n.key);if !k||same{return same,k}};n=n.next}
 return false,true
}
func sourceCfgLinkedToList[A any](s *sourceQuantifiedLinkedSet[A])(sourcewriterlist.List[A],bool){
 var no sourcewriterlist.List[A];if !s.known(){return no,false}
 if s.size==0{return sourcewriterlist.Nil[A](),true}
 i:=&sourceQuantifiedLinkedIterator[A]{cur:s.first}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){var no A;if !i.hasNext(){return no,false,true};v,k:=i.next();return v,k,k})
}
func sourceCfgOneBlockLinkedSets(w *sourceCfgOneBlockTraversalWitness)(*sourceQuantifiedLinkedSet[SilverBlock],*sourceQuantifiedLinkedSet[SilverEdge],bool){
 blocks,k:=sourceCfgLinkedEmpty(w,w.cfg.phase2.identityHash,func(a,b SilverBlock)(bool,bool){return a==b,sourceCfgPhase2BlockKnown(a)&&sourceCfgPhase2BlockKnown(b)});if !k{return nil,nil,false}
 edges,k:=sourceCfgLinkedEmpty(w,w.edgeHash,w.edgeEqual);return blocks,edges,k
}
func sourceCfgOneBlockCopy(x *SilverCfg,blocks *sourceQuantifiedLinkedSet[SilverBlock],edges *sourceQuantifiedLinkedSet[SilverEdge],entry SilverBlock,exit sourceoption.Option[SilverBlock],filterExit bool,w *sourceCfgOneBlockTraversalWitness)(*SilverCfg,bool){
 if filterExit{
  // Original Option.filter predicate contains once, selected true
  // preserves the exact retained Some(exit) occurrence.
  exists,k:=sourceCfgLinkedContains(blocks,exit.Get());if !k||!exists{return nil,false}
 }
 bs,k:=sourceCfgLinkedToList(blocks);if !k{return nil,false}
 es,k:=sourceCfgLinkedToList(edges);if !k||!w.cfg.cfgModule(){return nil,false}
 // Original cfg.copy body calls SilverCfg companion then fresh class.
 return sourceNewSilverCfgEmptyEdges(bs,es,entry,exit,w.cfg)
}
func sourceCfgPruneSingleAfterModule(x *SilverCfg,w *sourceCfgOneBlockTraversalWitness)(*SilverCfg,bool){
 if !w.known(x){return nil,false}
 entry:=x.sourceCfg.entry
 // Original entry/exit getter occurrences before queue/sets.
 exit:=x.sourceCfg.exit;if !exit.Known(){return nil,false}
 queue,k:=sourceCfgQueueEmpty[SilverBlock](w);if !k{return nil,false}
 blocks,edges,k:=sourceCfgOneBlockLinkedSets(w);if !k||!queue.append(entry){return nil,false}
 if _,k=blocks.add(entry);!k{return nil,false}
 if queue.length()!=1{return nil,false}
 // Original deque removeHead(false) same cell clear then advance.
 block:=queue.array[queue.start];queue.array[queue.start]=nil;queue.start=(queue.start+1)&(len(queue.array)-1)
 out,k:=sourceCfgEmptyOutEdges(x,block,w.cfg,w.seqEmpty);if !k||!out.IsEmpty()||queue.length()!=0{return nil,false}
 return sourceCfgOneBlockCopy(x,blocks,edges,entry,exit,true,w)
}
func sourceCfgSimplifySingle(x *SilverCfg,w *sourceCfgOneBlockTraversalWitness)(*SilverCfg,bool){
 if !w.known(x)||!w.module("CfgSimplifier"){return nil,false}
 entry:=x.sourceCfg.entry;exit:=x.sourceCfg.exit;if !exit.Known(){return nil,false}
 q,k:=sourceCfgQueueEmpty[SilverEdge](w);if !k{return nil,false}
 // Original mutable.Set() visited even though no edge enqueued.
 if !w.module("mutable.Set")||!w.emptyVarargs("mutable.Set"){return nil,false}
 keys,k:=sourceCfgBlockKeys(w.cfg.phase2);if !k{return nil,false}
 visited,k:=scalachamp.NewSourceDistinctSet(keys);if !k||visited.Len()!=0{return nil,false}
 blocks,edges,k:=sourceCfgOneBlockLinkedSets(w);if !k{return nil,false}
 if _,k=blocks.add(entry);!k{return nil,false}
 out,k:=sourceCfgEmptyOutEdges(x,entry,w.cfg,w.seqEmpty);if !k||!out.IsEmpty()||q.length()!=0{return nil,false}
 return sourceCfgOneBlockCopy(x,blocks,edges,entry,exit,true,w)
}
func sourceCfgAugmentSingle(x *SilverCfg,w *sourceCfgOneBlockTraversalWitness)(*SilverCfg,bool){
 if !w.known(x){return nil,false}
 // Original augment queue, heads mutable.Map(), independent linked
 // sets before entry and exit getter.
 q,k:=sourceCfgQueueEmpty[SilverBlock](w);if !k||!w.module("mutable.Map")||!w.emptyVarargs("mutable.Map"){return nil,false}
 keys,k:=sourceCfgBlockKeys(w.cfg.phase2);if !k{return nil,false}
 heads,k:=scalachamp.NewSourceMutableLookupMap[SilverBlock,SilverBlock](keys);if !k{return nil,false};n,k:=heads.Size();if !k||n!=0{return nil,false}
 blocks,edges,k:=sourceCfgOneBlockLinkedSets(w);if !k{return nil,false}
 entry:=x.sourceCfg.entry;exit:=x.sourceCfg.exit;if !exit.Known()||!q.append(entry){return nil,false}
 if _,k=blocks.add(entry);!k||q.length()!=1{return nil,false}
 block:=q.array[q.start];q.array[q.start]=nil;q.start=(q.start+1)&(len(q.array)-1)
 out,k:=sourceCfgEmptyOutEdges(x,block,w.cfg,w.seqEmpty);if !k||!out.IsEmpty()||q.length()!=0{return nil,false}
 // Original augment reuses retained exit without Option.filter.
 return sourceCfgOneBlockCopy(x,blocks,edges,entry,exit,false,w)
}
