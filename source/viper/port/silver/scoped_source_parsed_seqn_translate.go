// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Actual Translator.scala231–244 PVars option and PSeqn original
// complete collect/flatten/flatMap and filterNot/map before attachMeta.
package silver
import(
 "gobra-direct/viper/rt"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
// Actual Statements.scala14 val EmptyStmt = Seqn(Nil,Nil)() in
// selected source runtime; ordinary compatibility singleton separate.
var sourceParsedEmptyStmt rt.Lazy[*Seqn]
func actualSourceParsedEmptyStmt()*Seqn{
 return sourceParsedEmptyStmt.Get(func()*Seqn{
 empty,known:=newSourceParsedSeqn(sourceParsedSeqnFields{statements:sourcewriterlist.Nil[Stmt](),declarations:sourcewriterlist.Nil[Declaration]()},NoPosition,NoInfo,NoTrafos)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Statements.EmptyStmt"})};return empty
 })
}
func(x *Translator)sourceTranslateVars(st *PVars)Stmt{
 assign,known:=sourcePVarsAssign(st);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Vars assignment"})}
 // Original assign.map(stmt).getOrElse(Statements.EmptyStmt).
 mapped:=sourceoption.None[Stmt]();if assign.IsDefined(){mapped=sourceoption.Some(x.Stmt(assign.Get()))}
 if mapped.IsEmpty(){return actualSourceParsedEmptyStmt()};return mapped.Get()
}
func(x *Translator)sourceTranslateSeqnFields(st *PSeqn)(sourceParsedSeqnFields,bool){
 var no sourceParsedSeqnFields
 seqn,known:=sourcePSeqnStatements(st);if !known{return no,false}
 // Original collect total PF returns fresh Some or canonical None
 // for every statement, complete before independent flatten.
 plocals:=sourcewriterlist.Collect(seqn,func(s PStmt)(sourceoption.Option[*PVars],bool){
    if l,ok:=s.(*PVars);ok{return sourceoption.Some(l),true}
    return sourceoption.None[*PVars](),true
 })
 flattened,known:=sourcewriterlist.FlatMapOption(plocals,func(v sourceoption.Option[*PVars])sourceoption.Option[*PVars]{return v})
 if !known{return no,false}
 // Original locals = plocals.flatten.flatMap each actual vars.toSeq.map.
 locals,known:=sourcewriterlist.FlatMapSeq(flattened,func(p *PVars)(sourcewriterlist.List[*LocalVarDecl],sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],bool){
    var noV sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    o,known:=sourcePVarsFields(p);if !known{return sourcewriterlist.List[*LocalVarDecl]{},noV,false}
    vars,known:=sourcePDelimitedToSeq(o.vars);if !known{return sourcewriterlist.List[*LocalVarDecl]{},noV,false}
    mapped:=sourcewriterlist.Map(vars,func(v *PLocalVarDecl)*LocalVarDecl{
        name:=v.Idndef().Name();typ:=x.Ttyp(v.Typ())
        return NewLocalVarDecl(name,typ,TranslatorObj.LiftWhere(p),NewSourcePNodeInfo(v),NoTrafos)
    })
    return mapped,noV,true
 })
 if !known{return no,false}
 // Actual filterNot entire result before independent strict map(stmt).
 nonSkip:=sourcewriterlist.Filter(seqn,func(s PStmt)bool{_,skip:=s.(*PSkip);return !skip})
 statements:=sourcewriterlist.Map(nonSkip,x.Stmt)
 declarations,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](locals);if !known{return no,false}
 return sourceParsedSeqnFields{statements:statements,declarations:declarations},true
}
