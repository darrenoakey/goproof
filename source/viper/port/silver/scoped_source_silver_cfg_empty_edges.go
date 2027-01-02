// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Cfg.scala and SilverCfg.scala selected one-block/no-edge original
// source owner, actual inherited eager maps then cache.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSilverCfgWitness struct{
 self *sourceSilverCfgWitness
 phase2 *sourceCfgPhase2Witness
 mutableMapEmpty,immutableHashMapEmpty func()bool
 cfgModule,cfgClass func()bool
 cacheKeys *scalachamp.Ops[*SilverLoopHeadBlock]
}
func(w *sourceSilverCfgWitness)known()bool{return w!=nil&&w.self==w&&w.phase2.known()&&w.mutableMapEmpty!=nil&&w.immutableHashMapEmpty!=nil&&w.cfgModule!=nil&&w.cfgClass!=nil&&w.cacheKeys!=nil}
type sourceSilverCfgOwner struct{
 self *SilverCfg;w *sourceSilverCfgWitness
 blocks sourcewriterlist.List[SilverBlock]
 edges sourcewriterlist.List[SilverEdge]
 entry SilverBlock;exit sourceoption.Option[SilverBlock]
 incoming,outgoing scalachamp.Map[int32,sourcewriterlist.List[SilverEdge]]
 cache *scalachamp.SourceMutableLookupMap[*SilverLoopHeadBlock,sourcewriterlist.List[*LocalVar]]
}
func sourceSilverCfgKnown(x *SilverCfg)bool{
 if x==nil||x.Self()!=x||x.sourceCfg==nil||!x.sourceCfgHeld{return false}
 o:=x.sourceCfg
 return o.self==x&&o.w.known()&&o.blocks.Known()&&o.edges.Known()&&o.edges.IsEmpty()&&sourceCfgPhase2BlockKnown(o.entry)&&o.exit.Known()&&o.exit.IsDefined()&&o.exit.Get()==o.entry&&o.incoming.Valid()&&o.incoming.Len()==0&&o.outgoing.Valid()&&o.outgoing.Len()==0&&o.cache!=nil&&x.blocks==nil&&x.edges==nil&&x.entry==nil&&x.cache_==nil
}
func(x *SilverCfg)requireOrdinarySourceCfg(){if x.sourceCfg!=nil||x.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source SilverCfg raw projection/operation held"})}}
func sourceCfgEmptyEdgeGroupBy(edges sourcewriterlist.List[SilverEdge],w *sourceSilverCfgWitness)(scalachamp.Map[int32,sourcewriterlist.List[SilverEdge]],bool){
 var no scalachamp.Map[int32,sourcewriterlist.List[SilverEdge]]
 if !w.known()||!edges.Known()||!edges.IsEmpty()||!w.mutableMapEmpty(){return no,false}
 ints,k:=sourceCfgIntKeys();if !k{return no,false}
 groups,k:=scalachamp.NewSourceMutableLookupMap[int32,*sourcewriterlist.SourceAppendOnlyListBuffer[SilverEdge]](ints);if !k{return no,false}
 // Original IterableOps.groupBy mutable.Map.empty then iterator,
 // selected Nil no key callback, then immutable.HashMap.empty and
 // independent actual mutable map iterator.
 it,k:=sourcewriterlist.NewSourceListIterator(edges);if !k{return no,false};more,k:=it.HasNext();if !k||more||!w.immutableHashMapEmpty(){return no,false}
 ops,k:=scalachamp.NewMapOps(ints,sourcewriterlist.Same[SilverEdge,SilverEdge]);if !k{return no,false}
 result,k:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !k{return no,false}
 if !groups.IteratePairs(func(*scalachamp.SourceMutableMapPair[int32,*sourcewriterlist.SourceAppendOnlyListBuffer[SilverEdge]])bool{return false}){return no,false}
 return result,true
}
func sourceNewSilverCfgEmptyEdges(blocks sourcewriterlist.List[SilverBlock],edges sourcewriterlist.List[SilverEdge],entry SilverBlock,exit sourceoption.Option[SilverBlock],w *sourceSilverCfgWitness)(*SilverCfg,bool){
 if !w.known()||!blocks.Known()||blocks.IsEmpty()||!edges.Known()||!edges.IsEmpty()||!sourceCfgPhase2BlockKnown(entry)||!exit.Known()||exit.IsEmpty()||exit.Get()!=entry{return nil,false}
 only,k:=sourcewriterlist.Head(blocks);if !k||only!=entry{return nil,false}
 rest,k:=sourcewriterlist.DropOne(blocks);if !k||!rest.IsEmpty()||!w.cfgClass(){return nil,false}
 // Original class primary fields before inherited Cfg in/out maps,
 // then concrete cache mutable.Map() initialized independently.
 x:=&SilverCfg{};x.InitSelf(x);x.sourceCfgHeld=true
 o:=&sourceSilverCfgOwner{self:x,w:w,blocks:blocks,edges:edges,entry:entry,exit:exit}
 o.incoming,k=sourceCfgEmptyEdgeGroupBy(edges,w);if !k{return nil,false}
 o.outgoing,k=sourceCfgEmptyEdgeGroupBy(edges,w);if !k{return nil,false}
 pw:=w.phase2.phase1;if !pw.module("mutable.Map")||!pw.mapVarargs(){return nil,false}
 o.cache,k=scalachamp.NewSourceMutableLookupMap[*SilverLoopHeadBlock,sourcewriterlist.List[*LocalVar]](w.cacheKeys);if !k{return nil,false}
 x.sourceCfg=o
 return x,sourceSilverCfgKnown(x)
}
func sourceCfgEmptyOutEdges(x *SilverCfg,block SilverBlock,w *sourceSilverCfgWitness,seqEmpty func()bool)(sourcewriterlist.List[SilverEdge],bool){
 var no sourcewriterlist.List[SilverEdge]
 if !sourceSilverCfgKnown(x)||!sourceCfgPhase2BlockKnown(block)||x.sourceCfg.w!=w||seqEmpty==nil{return no,false}
 // Original outEdgesMap.getOrElse(block.id, Seq.empty).
 _,present,k:=x.sourceCfg.outgoing.Get(int32(block.Id()));if !k||present||!seqEmpty(){return no,false}
 return sourcewriterlist.Nil[SilverEdge](),true
}
