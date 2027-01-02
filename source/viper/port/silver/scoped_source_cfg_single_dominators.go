// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Dominators.scala39–174 and LoopDetector.scala232–251,359–399.
// Selected actual one-block/no-edge source paths; no algorithm bypass.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scalachamp")
type sourceCfgDominatorsWitness struct{
 self *sourceCfgDominatorsWitness
 traversal *sourceCfgOneBlockTraversalWitness
 class func(string)bool
 arrayModule func()bool
 classTag func(string)bool
 arrayAlloc func(string,int32)bool
 arrayRangeDefaultStep func()(int32,bool)
 dominatorsDFSDefaultIndex func()(int32,bool)
 reducibleDFSDefaultIndex func()(int32,bool)
 rangeCount func()bool
 rangeUntil func(int32,int32)bool
 rangeBy func(int32)bool
 vectorBuilder func()bool
 immutableMapModule func()bool
}
func(w *sourceCfgDominatorsWitness)known(x *SilverCfg)bool{return w!=nil&&w.self==w&&w.traversal.known(x)&&w.class!=nil&&w.arrayModule!=nil&&w.classTag!=nil&&w.arrayAlloc!=nil&&w.arrayRangeDefaultStep!=nil&&w.dominatorsDFSDefaultIndex!=nil&&w.reducibleDFSDefaultIndex!=nil&&w.rangeCount!=nil&&w.rangeUntil!=nil&&w.rangeBy!=nil&&w.vectorBuilder!=nil&&w.immutableMapModule!=nil}
type sourceCfgSingleDominators struct{
 self *sourceCfgSingleDominators;cfg *SilverCfg
 indices *scalachamp.SourceMutableLookupMap[SilverBlock,int32]
 relation scalachamp.Map[SilverBlock,SilverBlock]
}
func sourceCfgSingleIntRange(w *sourceCfgDominatorsWitness)([]int32,bool){
 // Original Array.range(0,1,1) uses Range.count before fresh Int
 // array; selected single loop assignment at n=0, i=0.
 if !w.arrayModule(){return nil,false};step,k:=w.arrayRangeDefaultStep();if !k||step!=1||!w.rangeCount()||!w.arrayAlloc("Int",1){return nil,false}
 a:=make([]int32,1);a[0]=0
 return a,true
}
func sourceCfgSingleDominatorsNew(x *SilverCfg,w *sourceCfgDominatorsWitness)(*sourceCfgSingleDominators,bool){
 if !w.known(x)||!w.class("Dominators"){return nil,false}
 t:=w.traversal;keys,k:=sourceCfgBlockKeys(t.cfg.phase2);if !k||!t.module("mutable.Map")||!t.emptyVarargs("mutable.Map"){return nil,false}
 indices,k:=scalachamp.NewSourceMutableLookupMap[SilverBlock,int32](keys);if !k{return nil,false}
 // Original array initialization in exact order and actual implicit
 // ClassTags for ofDim/fill; physical allocation witness mandatory.
 n:=x.sourceCfg.blocks.Len();if n!=1{return nil,false}
 if !w.arrayModule()||!w.classTag("Block")||!w.arrayAlloc("Block",1){return nil,false};blocks:=make([]SilverBlock,1)
 if !w.arrayModule()||!w.classTag("Int")||!w.arrayAlloc("Int",1){return nil,false};parents:=make([]int32,1)
 ancestors,k:=sourceCfgSingleIntRange(w);if !k{return nil,false}
 label,k:=sourceCfgSingleIntRange(w);if !k{return nil,false}
 if !w.arrayModule()||!w.classTag("mutable.Set[Int]")||!w.arrayAlloc("mutable.Set[Int]",1){return nil,false}
 buckets:=make([]*scalachamp.SourceDistinctSet[int32],1)
 if !t.module("mutable.Set")||!t.emptyVarargs("mutable.Set"){return nil,false}
 intKeys,k:=sourceCfgIntKeys();if !k{return nil,false};buckets[0],k=scalachamp.NewSourceDistinctSet(intKeys);if !k{return nil,false}
 if !w.arrayModule()||!w.classTag("Int")||!w.arrayAlloc("Int",1){return nil,false};sdom:=make([]int32,1)
 if !w.arrayModule()||!w.classTag("Int")||!w.arrayAlloc("Int",1){return nil,false};idom:=make([]int32,1)
 // Original dfs(entry,default0): indices.put, blocks/semidom writes,
 // successors getter (outEdges then empty List.map), foldLeft(empty).
 entry:=x.sourceCfg.entry
 index,k:=w.dominatorsDFSDefaultIndex();if !k||index!=0{return nil,false}
 if _,k=indices.Put(entry,index);!k{return nil,false};blocks[0]=entry;sdom[0]=0
 out,k:=sourceCfgEmptyOutEdges(x,entry,t.cfg,t.seqEmpty);if !k||!out.IsEmpty(){return nil,false}
 successors:=sourcewriterlist.Nil[SilverBlock]();if !successors.IsEmpty(){return nil,false}
 // Original both Range loops selected zero iterations:
 // (n-1 until 0 by -1), (1 until n).
 if !w.rangeUntil(0,0)||!w.rangeBy(-1)||!w.rangeUntil(1,1){return nil,false}
 // Retain initialized arrays, including no-op range loop state.
 if parents[0]!=0||ancestors[0]!=0||label[0]!=0||buckets[0].Len()!=0||sdom[0]!=0||idom[0]!=0{return nil,false}
 // Original for(index <- 0 until n) yield fresh pair then toMap.
 if !w.rangeUntil(0,1)||!w.vectorBuilder(){return nil,false}
 type pair struct{key,value SilverBlock}
 p:=&pair{blocks[0],blocks[idom[0]]}
 // Original complete Range map Vector result before immutable Map.from.
 v,k:=sourcewritervec.AppendOne(sourcewritervec.EmptySourceVector[*pair](),p);if !k{return nil,false}
 if !w.immutableMapModule(){return nil,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b SilverBlock)(bool,bool){return a==b,sourceCfgPhase2BlockKnown(a)&&sourceCfgPhase2BlockKnown(b)});if !k{return nil,false}
 b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
 it,k:=sourcewritervec.NewSourceFittingVectorIterator(v);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};q,k:=it.Next();if !k||q==nil||!b.Add(q.key,q.value){return nil,false}}
 relation:=b.Result();if !relation.Valid()||relation.Len()!=1{return nil,false}
 r:=&sourceCfgSingleDominators{cfg:x,indices:indices,relation:relation};r.self=r
 return r,true
}
func sourceCfgSingleReducible(x *SilverCfg,d *sourceCfgSingleDominators,w *sourceCfgDominatorsWitness)(bool,bool){
 if !w.known(x)||d==nil||d.self!=d||d.cfg!=x||x.sourceCfg.blocks.Len()!=1{return false,false}
 t:=w.traversal
 keys,k:=sourceCfgBlockKeys(t.cfg.phase2);if !k||!t.module("mutable.Map")||!t.emptyVarargs("mutable.Map"){return false,false}
 indices,k:=scalachamp.NewSourceMutableLookupMap[SilverBlock,int32](keys);if !k{return false,false}
 low,k:=sourceCfgSingleIntRange(w);if !k{return false,false}
 entry:=x.sourceCfg.entry;index,k:=w.reducibleDFSDefaultIndex();if !k||index!=0{return false,false};if _,k=indices.Put(entry,index);!k{return false,false}
 out,k:=sourceCfgEmptyOutEdges(x,entry,t.cfg,t.seqEmpty);if !k||!out.IsEmpty(){return false,false}
 // Original edges.foldLeft(empty) returns fresh initial Tuple3;
 // independent final fresh Tuple2 and _2 projection.
 initial:=&struct{index,low int32;reducible bool}{0,0,true}
 final:=&struct{index int32;reducible bool}{initial.index,initial.reducible&&0<=initial.low}
 if low[0]!=0{return false,false}
 return final.reducible,true
}
func sourceCfgSingleDetect(x *SilverCfg,loops scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]],w *sourceCfgDominatorsWitness)(*SilverCfg,bool){
 if !w.known(x)||!loops.Valid()||!w.traversal.module("LoopDetector"){return nil,false}
 d,k:=sourceCfgSingleDominatorsNew(x,w);if !k{return nil,false}
 reducible,k:=sourceCfgSingleReducible(x,d,w);if !k||!reducible{return nil,false}
 // Original edges.filter(isBackedge) selected Nil, then empty
 // foldLeft returns exact original loops map; fresh naturalLoops pair.
 filtered:=sourcewriterlist.Nil[SilverEdge]();if !filtered.IsEmpty(){return nil,false}
 pair:=&struct{loops scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]];dominators *sourceCfgSingleDominators}{loops,d}
 if !pair.loops.Valid(){return nil,false}
 return sourceCfgAugmentSingle(x,w.traversal)
}
