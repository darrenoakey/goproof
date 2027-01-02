// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original CfgGenerator.Phase2 lazy entry, exit, cfg and loops
// selected single straightline block and actual retained mutable maps.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp")
func sourceCfgPhase2Known(p *sourceCfgPhase2)bool{return p!=nil&&p.self==p&&p.w.known()&&p.blocks!=nil&&p.edges!=nil&&p.loops!=nil&&p.current.Known()&&p.current.IsDefined()&&p.current.Get()==0}
func sourceCfgPhase2Entry(p *sourceCfgPhase2)(SilverBlock,bool){
 if !sourceCfgPhase2Known(p){return nil,false}
 return p.entryLazy.GetQualified(func()(SilverBlock,bool){
  // Original blocks(0) actual mutable map lookup.
  b,found,k:=p.blocks.Get(0);return b,k&&found&&sourceCfgPhase2BlockKnown(b)
 },sourceCfgPhase2BlockKnown)
}
func sourceCfgPhase2Exit(p *sourceCfgPhase2)(SilverBlock,bool){
 if !sourceCfgPhase2Known(p){return nil,false}
 return p.exitLazy.GetQualified(func()(SilverBlock,bool){
  // Original Some(index).flatMap(blocks.get), selected Some
  // result; by-name default StatementBlock() unforced.
  b,found,k:=p.blocks.Get(p.current.Get());if !k||!found||!sourceCfgPhase2BlockKnown(b){return nil,false}
  value:=sourceoption.Some[SilverBlock](b)
  return value.Get(),true
 },sourceCfgPhase2BlockKnown)
}
func sourceCfgPhase2Cfg(p *sourceCfgPhase2,w *sourceSilverCfgWitness)(*SilverCfg,bool){
 if !sourceCfgPhase2Known(p)||!w.known()||w.phase2!=p.w{return nil,false}
 return p.cfgLazy.GetQualified(func()(*SilverCfg,bool){
  // Original companion before blocks.values.toList, edges.toList,
  // independent lazy entry and Some(exit).
  if !w.cfgModule(){return nil,false}
  values,k:=p.blocks.ValuesView();if !k{return nil,false}
  n,k:=values.KnownSize();if !k||n!=1{return nil,false}
  it,k:=values.Iterator();if !k{return nil,false}
  blocks,k:=sourcewriterlist.FromIteratorQualified(func()(SilverBlock,bool,bool){more,k:=it.HasNext();if !k||!more{return nil,false,k};v,k:=it.Next();return v,k,k});if !k{return nil,false}
  edges,k:=p.edges.SnapshotToList();if !k{return nil,false}
  entry,k:=sourceCfgPhase2Entry(p);if !k{return nil,false}
  exit,k:=sourceCfgPhase2Exit(p);if !k{return nil,false}
  return sourceNewSilverCfgEmptyEdges(blocks,edges,entry,sourceoption.Some(exit),w)
 },func(x *SilverCfg)bool{return sourceSilverCfgKnown(x)&&x.sourceCfg.w==w})
}
func sourceCfgPhase2Loops(p *sourceCfgPhase2,mapModule func()bool)(scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]],bool){
 var no scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]]
 if !sourceCfgPhase2Known(p)||mapModule==nil{return no,false}
 return p.loopsLazy.GetQualified(func()(scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]],bool){
  // Original mutable HashMap.toMap -> immutable.Map.from, selected
  // positive one/two bindings including overwritten initial block's
  // original loop information entry retained, not reconstructed.
  if !mapModule(){return no,false}
  n,k:=p.loops.Size();if !k||n<1||n>2{return no,false}
  ops,k:=scalachamp.NewMapOps(p.blockKeys,func(a,b scalachamp.Set[SilverBlock])(bool,bool){return a.Len()==0&&b.Len()==0,a.Valid()&&b.Valid()});if !k{return no,false}
  builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
  if !p.loops.IteratePairs(func(pair *scalachamp.SourceMutableMapPair[SilverBlock,scalachamp.Set[SilverBlock]])bool{return pair!=nil&&pair.Value().Valid()&&pair.Value().Len()==0&&builder.Add(pair.Key(),pair.Value())}){return no,false}
  result:=builder.Result();return result,result.Valid()&&result.Len()==n
 },func(m scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]])bool{return m.Valid()})
}
