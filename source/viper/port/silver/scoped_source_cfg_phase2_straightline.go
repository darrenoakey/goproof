// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// CfgGenerator.scala277–450 selected straight-line Phase2 construction.
package silver
import("gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp")
type sourceCfgPhase2Witness struct{
 self *sourceCfgPhase2Witness
 phase1 *sourceCfgPhase1Witness
 block *sourceCfgBlockWitness
 listEmpty,setEmpty,listBufferBuilder func()bool
 identityHash func(SilverBlock)(uint32,bool)
}
func(w *sourceCfgPhase2Witness)known()bool{return w!=nil&&w.self==w&&w.phase1.known()&&w.block.known()&&w.listEmpty!=nil&&w.setEmpty!=nil&&w.listBufferBuilder!=nil&&w.identityHash!=nil}
type sourceCfgTmpIndexed struct{stmt sourceCfgTmpStmt;index int32}
type sourceCfgLoopEntry struct{block SilverBlock;after int32}
type sourceCfgTmpEdge struct{} // no value admitted in straight-line scope
type sourceCfgPhase2 struct{
 self *sourceCfgPhase2;w *sourceCfgPhase2Witness;first *sourceCfgPhase1
 blocks *scalachamp.SourceMutableLookupMap[int32,SilverBlock]
 edges *sourcewriterlist.SourceAppendOnlyListBuffer[SilverEdge]
 tmpStmts *sourcewriterlist.SourceAppendOnlyListBuffer[Stmt]
 tmpEdges *sourcewriterlist.SourceAppendOnlyListBuffer[*sourceCfgTmpEdge]
 loopStack sourcewriterlist.List[*sourceCfgLoopEntry]
 current sourceoption.Option[int32]
 loops *scalachamp.SourceMutableLookupMap[SilverBlock,scalachamp.Set[SilverBlock]]
 blockKeys *scalachamp.Ops[SilverBlock]
 entryLazy,exitLazy rt.Lazy[SilverBlock]
 cfgLazy rt.Lazy[*SilverCfg]
 loopsLazy rt.Lazy[scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]]]
}
func sourceCfgPhase2BlockKnown(b SilverBlock)bool{x,k:=b.(*StatementBlock[Stmt,Exp]);return k&&sourceCfgStatementBlockKnown(x)}
func sourceCfgIntKeys()(*scalachamp.Ops[int32],bool){
 return scalachamp.NewOps(func(x int32)(uint32,bool){return uint32(x),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true})
}
func sourceCfgBlockKeys(w *sourceCfgPhase2Witness)(*scalachamp.Ops[SilverBlock],bool){
 if !w.known(){return nil,false}
 return scalachamp.NewOps(func(b SilverBlock)(uint32,bool){if !sourceCfgPhase2BlockKnown(b){return 0,false};return w.identityHash(b)},func(a,b SilverBlock)(bool,bool){return a==b,sourceCfgPhase2BlockKnown(a)&&sourceCfgPhase2BlockKnown(b)},func(a,b SilverBlock)(bool,bool){return a==b,sourceCfgPhase2BlockKnown(a)&&sourceCfgPhase2BlockKnown(b)})
}
func sourceCfgPhase2FreshMap[K,V any](w *sourceCfgPhase2Witness,keys *scalachamp.Ops[K])(*scalachamp.SourceMutableLookupMap[K,V],bool){
 if !w.phase1.module("mutable.Map")||!w.phase1.mapVarargs(){return nil,false};return scalachamp.NewSourceMutableLookupMap[K,V](keys)
}
func sourceCfgPhase2FreshBuffer[A any](w *sourceCfgPhase2Witness)(*sourcewriterlist.SourceAppendOnlyListBuffer[A],bool){
 if !w.phase1.module("ListBuffer")||!w.phase1.bufferVarargs(){return nil,false};return sourcewriterlist.NewSourceAppendOnlyListBuffer[A](),true
}
func(p *sourceCfgPhase2)addBlock(index int32,block SilverBlock)bool{
 // Original heads(index): empty loopStack.headOption and empty
 // List.map then .toSet; no loop head selected.
 if !p.loopStack.Known()||!p.loopStack.IsEmpty()||!p.w.setEmpty(){return false}
 heads,k:=scalachamp.Empty(p.blockKeys,scalachamp.SetFactory);if !k{return false}
 // Original _loops.put(block,heads) then independent blocks.put.
 if _,k=p.loops.Put(block,heads);!k{return false}
 _,k=p.blocks.Put(index,block);return k
}
func(p *sourceCfgPhase2)finalizeBlock()bool{
 // Original current.foreach; current is known Some in straight line.
 if !p.current.Known()||p.current.IsEmpty(){return false}
 index:=p.current.Get()
 stmts,k:=p.tmpStmts.SnapshotToList();if !k||stmts.IsEmpty(){return false}
 // Original specialized Label/invariant pattern does not match
 // selected regular straight-line statement list.
 first,k:=sourcewriterlist.Head(stmts);if !k{return false}
 if _,isLabel:=first.(*Label);isLabel{return false}
 b,k:=sourceCfgNewStatementBlock(stmts,false,p.w.block);if !k||!p.addBlock(index,b){return false}
 return p.tmpStmts.ClearRetained()
}
func sourceCfgNewPhase2(first *sourceCfgPhase1,w *sourceCfgPhase2Witness)(*sourceCfgPhase2,bool){
 if first==nil||first.self!=first||!w.known()||first.w!=w.phase1||!w.phase1.class("Phase2"){return nil,false}
 p:=&sourceCfgPhase2{w:w,first:first};p.self=p
 // Original independent constructor field initializers in declaration
 // order; lazy entry/exit/cfg/loops remain untouched in run.
 ints,k:=sourceCfgIntKeys();if !k{return nil,false}
 p.blocks,k=sourceCfgPhase2FreshMap[int32,SilverBlock](w,ints);if !k{return nil,false}
 p.edges,k=sourceCfgPhase2FreshBuffer[SilverEdge](w);if !k{return nil,false}
 p.tmpStmts,k=sourceCfgPhase2FreshBuffer[Stmt](w);if !k{return nil,false}
 p.tmpEdges,k=sourceCfgPhase2FreshBuffer[*sourceCfgTmpEdge](w);if !k{return nil,false}
 if !w.listEmpty(){return nil,false};p.loopStack=sourcewriterlist.Nil[*sourceCfgLoopEntry]()
 p.current=sourceoption.None[int32]()
 p.blockKeys,k=sourceCfgBlockKeys(w);if !k{return nil,false}
 p.loops,k=sourceCfgPhase2FreshMap[SilverBlock,scalachamp.Set[SilverBlock]](w,p.blockKeys);if !k{return nil,false}
 // Original ListBuffer.zipWithIndex strict builder before actual
 // CheckedIterator, fresh tuple and append for every tmp statement.
 if !w.listBufferBuilder(){return nil,false}
 indexed:=sourcewriterlist.NewSourceAppendOnlyListBuffer[*sourceCfgTmpIndexed]()
 it,k:=first.stmts.Iterator();if !k{return nil,false}
 var index int32
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};stmt,k:=it.Next();if !k||!indexed.AddOne(&sourceCfgTmpIndexed{stmt,index}){return nil,false};index++}
 // Actual ListBuffer builder result returns same buffer; original
 // independent foreach iterator after complete zip.
 loop,k:=indexed.Iterator();if !k{return nil,false}
 for{
  more,k:=loop.HasNext();if !k{return nil,false};if !more{break}
  pair,k:=loop.Next();if !k||pair==nil{return nil,false}
  if _,wrapped:=pair.stmt.(*sourceCfgTmpWrapped);!wrapped{n,k:=p.tmpStmts.Length();if !k{return nil,false};if n!=0&&!p.finalizeBlock(){return nil,false}}
  switch stmt:=pair.stmt.(type){
  case *sourceCfgTmpEmpty:
   if !p.current.IsEmpty(){return nil,false} // noninitial label/edge held
   p.current=sourceoption.Some(pair.index)
   b,k:=sourceCfgNewStatementBlock(sourcewriterlist.Nil[Stmt](),true,w.block);if !k||!p.addBlock(pair.index,b){return nil,false}
  case *sourceCfgTmpWrapped:
   if stmt==nil||!p.tmpStmts.AddOne(stmt.stmt){return nil,false}
  default:return nil,false
  }
 }
 n,k:=p.tmpStmts.Length();if !k||n!=0&&!p.finalizeBlock(){return nil,false}
 // Original tmpEdges.map(finalizeEdge).foreach(addEdge); selected
 // empty ListBuffer still performs strict builder and independent iterators.
 if !w.listBufferBuilder(){return nil,false}
 mapped:=sourcewriterlist.NewSourceAppendOnlyListBuffer[SilverEdge]()
 raw,k:=p.tmpEdges.Iterator();if !k{return nil,false};more,k:=raw.HasNext();if !k||more{return nil,false}
 complete,k:=mapped.Iterator();if !k{return nil,false};more,k=complete.HasNext();if !k||more{return nil,false}
 return p,true
}
