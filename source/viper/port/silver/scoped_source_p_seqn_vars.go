// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original FastParser stmtBlock/localVars, ParseAst PSeqn/PVars/PAssign,
// and ParseAstKeyword.scala68–72 selected actual PDelimited.update.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePSeqnOwner struct{
 self *PSeqn
 group *PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]
 inner *PDelimited[PStmt,*ND[rt.Option[*PReserved]]]
}
func newSourcePSeqn(g *PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]],pos Pos)*PSeqn{
 x:=NewPSeqn(g,pos);x.sourceSeqn=&sourcePSeqnOwner{x,g,g.Inner()}
 if _,known:=sourcePSeqnFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn constructor"})};return x
}
func sourcePSeqnFields(x *PSeqn)(*sourcePSeqnOwner,bool){
 if x==nil||x.Self()!=x||x.sourceSeqn==nil{return nil,false}
 o:=x.sourceSeqn;if o.self!=x||!sourcePDelimitedRef(o.group,x.ss)||o.group.Inner()!=o.inner{return nil,false}
 _,known:=sourcePDelimitedFields(o.inner);return o,known
}
func sourcePSeqnStatements(x *PSeqn)(sourcewriterlist.List[PStmt],bool){
 var no sourcewriterlist.List[PStmt];o,known:=sourcePSeqnFields(x);if !known{return no,false};return sourcePDelimitedToSeq(o.group.Inner())
}
type sourcePVarsInit struct{op *PReserved;rhs PExp}
type sourcePVarsOwner struct{
 self *PVars
 vars *PDelimited[*PLocalVarDecl,*PReserved]
 init sourceoption.Option[*sourcePVarsInit]
}
func sourcePVarsFields(x *PVars)(*sourcePVarsOwner,bool){
 if x==nil||x.Self()!=x||x.sourceVars==nil{return nil,false}
 o:=x.sourceVars
 if o.self!=x||!sourcePDelimitedRef(o.vars,x.vars)||!o.init.Known()||o.init.IsEmpty()!=x.init.IsEmpty(){return nil,false}
 if _,known:=sourcePDelimitedFields(o.vars);!known{return nil,false}
 if o.init.IsDefined(){v:=o.init.Get();n:=x.init.Get();if v==nil||!sourcePDelimitedRef(v.op,n.F1)||!sourcePDelimitedRef(v.rhs,n.F2){return nil,false}}
 return o,true
}
func sourceParserLocalVars(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PVars]]{
 type parts=rt.Tuple2[*PDelimited[*PLocalVarDecl,*PReserved],sourceoption.Option[*sourcePVarsInit]]
 return fpWrap("localVars",func()fastparse.P[parts]{
    vars:=b.NonEmptyIdnTypeList(PLocalVarDeclObj.Apply)
    init:=fastparse.Map(fpLw(fastparse.Seq2(b.reservedSym(Assign),b.Exp())),func(v rt.Tuple2[*PReserved,PExp])*sourcePVarsInit{return &sourcePVarsInit{v.F1,v.F2}})
    return fastparse.Seq2NW(vars,fastparse.Map(fastparse.Opt(init),sourceParserOption[*sourcePVarsInit]))
 },func(k *PReserved,t parts,pos Pos)*PVars{
    native:=rt.None[rt.Tuple2[*PReserved,PExp]]();if t.F2.IsDefined(){v:=t.F2.Get();native=rt.Some(rt.T2(v.op,v.rhs))}
    x:=NewPVars(k,t.F1,native,pos);x.sourceVars=&sourcePVarsOwner{x,t.F1,t.F2}
    if _,known:=sourcePVarsFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed source PVars constructor"})};return x
 })
}
type sourceDelimitedUpdatePair[A,D,U any]struct{original *sourcePDelimitedPair[A,D];replacement U}
func sourcePDelimitedUpdate[A,D,U any](x *PDelimited[A,D],replacement sourcewriterlist.List[U])(*PDelimited[U,D],bool){
 o,known:=sourcePDelimitedFields(x);if !known||!replacement.Known(){return nil,false}
 rt.Assert(o.first.IsEmpty()&&replacement.IsEmpty()||o.first.IsDefined()&&o.inner.Len()==replacement.Len()-1,func()string{return "assertion failed"})
 if replacement.IsEmpty(){return newSourcePDelimited(sourceoption.None[U](),sourcewriterlist.Nil[*sourcePDelimitedPair[U,D]](),o.end,x.Pos()),true}
 // Actual Some(replacement.head) before strict inner.zip(replacement.tail)
 // and independent map of pair of retained original tuple + replacement.
 first:=sourceoption.Some(sourcewriterlist.Head(replacement))
 paired:=sourcewriterlist.ZipWith(o.inner,sourcewriterlist.DropOne(replacement),func(a *sourcePDelimitedPair[A,D],b U)*sourceDelimitedUpdatePair[A,D,U]{return &sourceDelimitedUpdatePair[A,D,U]{a,b}})
 mapped:=sourcewriterlist.Map(paired,func(v *sourceDelimitedUpdatePair[A,D,U])*sourcePDelimitedPair[U,D]{return &sourcePDelimitedPair[U,D]{v.original.delimiter,v.replacement}})
 return newSourcePDelimited(first,mapped,o.end,x.Pos()),true
}
type sourcePAssignmentOwner struct{
 self *PAssign
 targets *PDelimited[PAssignTarget,*PReserved]
 op sourceoption.Option[*PReserved]
 rhs PExp
}
func sourcePAssignmentFields(x *PAssign)(*sourcePAssignmentOwner,bool){
 if x==nil||x.Self()!=x||x.sourceAssignment==nil{return nil,false}
 o:=x.sourceAssignment
 if o.self!=x||!sourcePDelimitedRef(o.targets,x.targets)||!sourcePDelimitedOptionMatches(x.op,o.op)||!sourcePDelimitedRef(o.rhs,x.rhs){return nil,false}
 _,known:=sourcePDelimitedFields(o.targets);return o,known
}
func sourcePVarsAssign(x *PVars)(sourceoption.Option[*PAssign],bool){
 var no sourceoption.Option[*PAssign];o,known:=sourcePVarsFields(x);if !known{return no,false}
 if o.init.IsEmpty(){return sourceoption.None[*PAssign](),true}
 i:=o.init.Get()
 vars,known:=sourcePDelimitedToSeq(o.vars);if !known{return no,false}
 uses:=sourcewriterlist.Map(vars,func(v *PLocalVarDecl)PAssignTarget{return sourceTypedVarDeclToIdnUse(v)})
 updated,known:=sourcePDelimitedUpdate(o.vars,uses);if !known{return no,false}
 op:=sourceoption.Some(i.op)
 p:=NewPAssign(updated,sourcePDelimitedProjection(op),i.rhs,x.Pos());p.sourceAssignment=&sourcePAssignmentOwner{p,updated,op,i.rhs}
 if _,known:=sourcePAssignmentFields(p);!known{return no,false};return sourceoption.Some(p),true
}
