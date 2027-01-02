// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala selected retained contracts and ignored label collect.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
func ScopedSourceSiliconMethodPres(m *Method)(SourceDomainSeq[Exp],bool){
 c,k:=sourceTerminationMethodContractsOf(m);return c.pres,k
}
func ScopedSourceSiliconMethodPosts(m *Method)(SourceDomainSeq[Exp],bool){
 c,k:=sourceTerminationMethodContractsOf(m);return c.posts,k
}
func ScopedSourceSiliconMethodBodyOrAssumeFalse(m *Method)(*Seqn,bool){
 if _,k:=sourceTerminationMethodContractsOf(m);!k{return nil,false}
 b:=m.BodyOrAssumeFalse();return b,b!=nil&&sourcePureFunctionNodeOwned(b)
}
func ScopedSourceCfgIgnoredInvLabels(c *SilverCfg)(sourcewriterlist.List[*Label],bool){
 var no sourcewriterlist.List[*Label]
 if !sourceSilverCfgKnown(c){return no,false}
 // Original collect applies the guard on actual StatementBlock, then
 // only selected invs.None path no collectFirst; flatten uses Option
 // iterator, toSeq on immutable List retains exact result.
 opts,k:=sourcewriterlist.CollectQualified(c.sourceCfg.blocks,func(raw SilverBlock)(sourceoption.Option[*Label],bool,bool){
  b,match:=raw.(*StatementBlock[Stmt,Exp]);if !match{return sourceoption.None[*Label](),false,false}
  if !sourceCfgStatementBlockKnown(b)||!b.sourceCfgStatement.invs.IsEmpty(){return sourceoption.None[*Label](),false,false}
  return sourceoption.None[*Label](),false,true
 });if !k{return no,false}
 return sourcewriterlist.FlatMapActualOption(opts,func(o sourceoption.Option[*Label])(sourceoption.Option[*Label],bool){return o,o.Known()})
}
