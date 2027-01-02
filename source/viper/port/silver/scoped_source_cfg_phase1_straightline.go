// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// CfgGenerator.scala109–259 selected straight-line Phase1 actual
// temporary statements and retained source ListBuffer.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourceCfgTmpLabel struct{name string}
type sourceCfgTmpStmt interface{sourceCfgTmp()}
type sourceCfgTmpEmpty struct{_ byte}
type sourceCfgTmpWrapped struct{stmt Stmt}
func(*sourceCfgTmpEmpty)sourceCfgTmp(){}
func(*sourceCfgTmpWrapped)sourceCfgTmp(){}
type sourceCfgDeclStmtOwner struct{self *LocalVarDeclStmt;local *LocalVarDecl;pos Position;info Info}
func sourceCfgDeclStmtKnown(x *LocalVarDeclStmt)bool{return x!=nil&&x.Self()==x&&x.sourceCfgDecl!=nil&&x.sourceCfgDecl.self==x&&x.sourceCfgDecl.local==x.decl&&x.sourceCfgDecl.pos==x.Pos()&&x.sourceCfgDecl.info==x.Info()&&x.ErrT()==NoTrafos}
type sourceCfgPhase1Witness struct{
 self *sourceCfgPhase1Witness
 class func(string)bool
 module func(string)bool
 mapVarargs,bufferVarargs,declDefaultTrafo func()bool
}
func(w *sourceCfgPhase1Witness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.module!=nil&&w.mapVarargs!=nil&&w.bufferVarargs!=nil&&w.declDefaultTrafo!=nil}
type sourceCfgPhase1 struct{
 self *sourceCfgPhase1;w *sourceCfgPhase1Witness
 ast Stmt;preserve bool
 labels *scalachamp.SourceMutableLookupMap[*sourceCfgTmpLabel,int32]
 stmts *sourcewriterlist.SourceAppendOnlyListBuffer[sourceCfgTmpStmt]
}
func sourceCfgTmpLabelOps()(*scalachamp.Ops[*sourceCfgTmpLabel],bool){
 return scalachamp.NewOps(func(x *sourceCfgTmpLabel)(uint32,bool){if x==nil{return 0,false};h,k:=scalavalue.ScalaUTF16StringHash(x.name);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("TmpLabel",h)},func(a,b *sourceCfgTmpLabel)(bool,bool){if a==nil||b==nil{return false,false};if a==b{return true,true};return SourceCauseStringEqual(a.name,b.name)},func(a,b *sourceCfgTmpLabel)(bool,bool){return a==b,a!=nil&&b!=nil})
}
func sourceCfgPhase1SeqnFields(x *Seqn)(sourceTerminationSeqnFieldsValue,bool){
 if sourceGeneratedSeqnScopeMarked(x){s,d,k:=sourceGeneratedSeqnScopeFields(x);return sourceTerminationSeqnFieldsValue{SourceDomainSeqVector(s),d},k}
 return sourceTerminationSeqnAnyFields(x)
}
func(p *sourceCfgPhase1)wrap(s Stmt)bool{
 if !p.w.module("WrappedStmt")||!p.w.class("WrappedStmt"){return false}
 return p.stmts.AddOne(&sourceCfgTmpWrapped{stmt:s})
}
func(p *sourceCfgPhase1)run(s Stmt)bool{
 if !sourcePureFunctionNodeOwned(s){return false}
 if seq,k:=s.(*Seqn);k{
  fields,k:=sourceCfgPhase1SeqnFields(seq);if !k{return false}
  // Original scopedDecls.collect LocalVarDecl strict concrete family
  // before each fresh LocalVarDeclStmt and WrappedStmt constructor.
  pf:=func(d Declaration)(*LocalVarDecl,bool,bool){v,k:=d.(*LocalVarDecl);if !k{return nil,false,true};return v,true,sourcePureFunctionNodeOwned(v)}
  var locals SourceDomainSeq[*LocalVarDecl]
  if fields.declarations.list.Known(){v,k:=sourcewriterlist.CollectQualified(fields.declarations.list,pf);if !k{return false};locals=SourceDomainSeqList(v)}else{
   v,k:=sourcewritervec.CollectFittingVectorIterator(fields.declarations.vector,pf);if !k{return false};locals=SourceDomainSeqVector(v)
  }
  if !sourceLibrarySeqForall(locals,func(local *LocalVarDecl)bool{
   if !p.w.module("LocalVarDeclStmt"){return false}
   // Actual first list local, then curried pos/info and default errT.
   pos,info:=local.Pos(),local.Info();if !p.w.declDefaultTrafo()||!p.w.class("LocalVarDeclStmt"){return false}
   d:=NewLocalVarDeclStmt(local,pos,info,NoTrafos);d.sourceCfgDecl=&sourceCfgDeclStmtOwner{d,local,pos,info}
   return sourceCfgDeclStmtKnown(d)&&p.wrap(d)
  }){return false}
  // Original independent ss.foreach(run) on same retained family.
  return sourceLibrarySeqForall(fields.statements,p.run)
 }
 switch s.(type){
 case *LocalVarAssign,*FieldAssign,*Inhale,*Exhale,*Fold,*Unfold,*Package,*Apply,*MethodCall,*NewStmt,*Assert,*LocalVarDeclStmt,*Assume,*Quasihavoc,*Quasihavocall:
  return p.wrap(s)
 }
 // Actual branch/label/loop/extension source owners held separately.
 return false
}
func sourceCfgNewPhase1(ast Stmt,preserve bool,w *sourceCfgPhase1Witness)(*sourceCfgPhase1,bool){
 if !w.known()||!sourcePureFunctionNodeOwned(ast)||!w.class("Phase1")||!w.module("mutable.Map")||!w.mapVarargs(){return nil,false}
 ops,k:=sourceCfgTmpLabelOps();if !k{return nil,false}
 labels,k:=scalachamp.NewSourceMutableLookupMap[*sourceCfgTmpLabel,int32](ops);if !k{return nil,false}
 if !w.module("ListBuffer")||!w.bufferVarargs(){return nil,false}
 p:=&sourceCfgPhase1{w:w,ast:ast,preserve:preserve,labels:labels,stmts:sourcewriterlist.NewSourceAppendOnlyListBuffer[sourceCfgTmpStmt]()};p.self=p
 if !w.module("EmptyStmt")||!w.class("EmptyStmt")||!p.stmts.AddOne(&sourceCfgTmpEmpty{})||!p.run(ast){return nil,false}
 return p,true
}
