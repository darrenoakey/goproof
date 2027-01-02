// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Block.scala actual selected StatementBlock and original Block atomic
// ID module, source logical ownership; actual atomic calls unbound.
package silver
import("gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceCfgBlockWitness struct{
 self *sourceCfgBlockWitness
 module func(*BlockObjT)(first,known bool)
 atomicClass func()bool
 newAtomicZero func()(any,bool)
 atomicKnown func(any)bool
 incrementAndGet func(any)(int32,bool)
 statementModule,statementClass,defaultStmts,defaultInvs,defaultLoopId func()bool
}
func(w *sourceCfgBlockWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.atomicClass!=nil&&w.newAtomicZero!=nil&&w.atomicKnown!=nil&&w.incrementAndGet!=nil&&w.statementModule!=nil&&w.statementClass!=nil&&w.defaultStmts!=nil&&w.defaultInvs!=nil&&w.defaultLoopId!=nil}
type sourceCfgBlockModuleOwner struct{self *BlockObjT;w *sourceCfgBlockWitness;atomic any;expected int32}
func sourceCfgBlockNextId(w *sourceCfgBlockWitness)(int32,bool){
 if !w.known(){return 0,false}
 x:=BlockObj;first,k:=w.module(x);if !k{return 0,false}
 if first{
  if x.sourceCfgBlock!=nil||x.sourceNativeCfgBlock||!w.atomicClass(){return 0,false}
  a,k:=w.newAtomicZero();if !k||a==nil||!w.atomicKnown(a){return 0,false}
  x.sourceCfgBlock=&sourceCfgBlockModuleOwner{self:x,w:w,atomic:a}
 }
 o:=x.sourceCfgBlock
 if o==nil||o.self!=x||o.w!=w||x.sourceNativeCfgBlock||!w.atomicKnown(o.atomic){return 0,false}
 n,k:=w.incrementAndGet(o.atomic);if !k||n!=o.expected+1{return 0,false}
 o.expected=n;return n,true
}
type sourceCfgStatementBlockOwner[S,E any]struct{
 self *StatementBlock[S,E]
 id int32;stmts sourcewriterlist.List[S]
 invs sourceoption.Option[sourcewriterlist.List[E]]
 loopId sourceoption.Option[sourceoption.Option[int32]]
 w *sourceCfgBlockWitness
}
func sourceCfgStatementBlockKnown[S,E any](b *StatementBlock[S,E])bool{
 if b==nil||b.sourceCfgStatement==nil{return false}
 o:=b.sourceCfgStatement
 return o.self==b&&o.w.known()&&BlockObj.sourceCfgBlock!=nil&&BlockObj.sourceCfgBlock.w==o.w&&int(o.id)==b.id&&b.stmts==nil&&b.invs.IsEmpty()&&b.loopId.IsEmpty()&&o.stmts.Known()&&o.invs.Known()&&o.invs.IsEmpty()&&o.loopId.Known()&&o.loopId.IsEmpty()
}
func(b *StatementBlock[S,E])requireOrdinaryCfgStatement(){if b.sourceCfgStatement!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG StatementBlock raw projection held"})}}
func sourceCfgNewStatementBlock(stmts sourcewriterlist.List[Stmt],useDefault bool,w *sourceCfgBlockWitness)(*StatementBlock[Stmt,Exp],bool){
 if !w.known()||!stmts.Known()||!w.statementModule(){return nil,false}
 if useDefault{if !stmts.IsEmpty()||!w.defaultStmts(){return nil,false}}
 // Original fresh class demand before constructor arguments and
 // independent Block.nextId then the two generated defaults.
 if !w.statementClass(){return nil,false}
 id,k:=sourceCfgBlockNextId(w);if !k||!w.defaultInvs(){return nil,false}
 invs:=sourceoption.None[sourcewriterlist.List[Exp]]()
 if !w.defaultLoopId(){return nil,false}
 loopId:=sourceoption.None[sourceoption.Option[int32]]()
 b:=&StatementBlock[Stmt,Exp]{id:int(id),invs:rt.None[[]Exp](),loopId:rt.None[rt.Option[int]]()}
 b.sourceCfgStatement=&sourceCfgStatementBlockOwner[Stmt,Exp]{self:b,id:id,stmts:stmts,invs:invs,loopId:loopId,w:w}
 return b,sourceCfgStatementBlockKnown(b)
}
func ScopedSourceCfgStatementBlockStatements(b *StatementBlock[Stmt,Exp])(sourcewriterlist.List[Stmt],bool){
 if !sourceCfgStatementBlockKnown(b){return sourcewriterlist.List[Stmt]{},false};return b.sourceCfgStatement.stmts,true
}
