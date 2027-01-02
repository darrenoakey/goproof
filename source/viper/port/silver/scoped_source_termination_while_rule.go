// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala142–239 selected parsed While and List tuple.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceMethodWhileEntryCheck(b *MethodCheckBase,w *While,context *MContext,decWhile *DecreasesSpecification)(sourceoption.Option[Stmt],bool){
 no:=sourceoption.None[Stmt]()
 caller,k:=sourceMethodSpecByName(b,context.MethodName());if !k{return no,false}
 spec,k:=sourceDecreasesSpecificationFields(caller);if !k{return no,false}
 if spec.tuple.IsEmpty(){return no,true}
 t:=spec.tuple.Get()
 errT,k:=sourceMethodTerminationErrTrafo(w,2);if !k{return no,false}
 factory,k:=sourceNewReasonTrafoFactory(t);if !k{return no,false}
 reason,k:=sourceReasonFactoryGenerate(factory,w,1);if !k{return no,false}
 cond,k:=sourceDecreasesConditionOrTrue(t);if !k{return no,false}
 old:=NewOld(cond,NoPosition,NoInfo,NoTrafos)
 required:=NewAnd(old,w.Cond(),NoPosition,NoInfo,NoTrafos)
 // Actual first Some argument before independent termination condition.
 req:=sourceoption.Some[Exp](required)
 dest,k:=sourceDecreasesTerminationCondition(decWhile);if !k{return no,false}
 given:=sourceoption.Some(dest)
 assertion,k:=sourceTerminationCreateConditionCheck(req,given,errT,reason,sourceTerminationWithReasonMeta);if !k{return no,false}
 return sourceoption.Some(assertion),true
}
func sourceMethodWhileBody(b *MethodCheckBase,w *While,decWhile *DecreasesSpecification,n int32)(*Seqn,bool){
 o,k:=sourceMethodCheckFields(b);if !k{return nil,false}
 t,k:=o.self.(*Trafo);if !k{return nil,false}
 spec,k:=sourceDecreasesSpecificationFields(decWhile);if !k{return nil,false}
 if spec.tuple.IsEmpty(){return w.Body(),true}
 whileTuple:=spec.tuple.Get()
 copies,k:=sourceWhileCopyTuple(&t.ProgramManagerBase,whileTuple,n);if !k{return nil,false}
 errT,k:=sourceMethodTerminationErrTrafo(whileTuple,3);if !k{return nil,false}
 factory,k:=sourceNewReasonTrafoFactory(whileTuple);if !k{return nil,false}
 reason,k:=sourceReasonFactoryGenerate(factory,whileTuple,2);if !k{return nil,false}
 required:=NewAnd(copies.condition,w.Cond(),NoPosition,NoInfo,NoTrafos)
 req:=sourceoption.Some[Exp](required)
 cond,k:=sourceDecreasesClauseCondition(whileTuple);if !k{return nil,false}
 assertion,k:=sourceTerminationCreateConditionCheck(req,cond,errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
 // Independent second fresh Some and original stored tuple getter.
 req=sourceoption.Some[Exp](required)
 fields,k:=sourceDecreasesFields(whileTuple);if !k{return nil,false}
 tupleCheck,k:=sourceTerminationCreateTupleCheck(&t.DecreasesCheckBase,req,copies.oldTuple,fields.tuple,errT,factory);if !k{return nil,false}
 stmts,k:=sourceDomainCovariant[*LocalVarAssign,Stmt](copies.assignments);if !k{return nil,false}
 stmts,k=sourceWhileAppendStmt(stmts,w.Body());if !k{return nil,false}
 stmts,k=sourceWhileAppendStmt(stmts,assertion);if !k{return nil,false}
 stmts,k=sourceWhileAppendStmt(stmts,tupleCheck);if !k{return nil,false}
 return sourceTerminationProofSeqnFamilies(stmts,copies.declarations,NoPosition,NoInfo,NoTrafos)
}
func sourceMethodWhileRule(b *MethodCheckBase,w *While,context *MContext)(Stmt,bool){
 o,k:=sourceMethodContextFields(context);if !k||o.outer!=b{return nil,false}
 tr,k:=b.methodCheckSelf.(*Trafo);if !k{return nil,false}
 if _,k:=sourceParsedWhileFields(w);!k{return nil,false}
 spec,k:=sourceDecreasesSpecificationFromNode(w);if !k{return nil,false}
 contains,k:=sourceNestedContainsPredicateInstances(spec);if !k{return nil,false}
 if contains{context.SetNestedRequired(true)}
 done,k:=sourcePluginUniqueInfo[*Transformed](w.Info(),make(map[*ConsInfo]bool));if !k{return nil,false}
 if done.IsDefined(){return w,true}
 // Original independent getWhileDecreasesSpecification, then the
 // original counter read/write before entry and loop body checks.
 decWhile,k:=sourceDecreasesSpecificationFromNode(w);if !k{return nil,false}
 n:=b.whileCounter;b.whileCounter++
 entry,k:=sourceMethodWhileEntryCheck(b,w,context,decWhile);if !k{return nil,false}
 body,k:=sourceMethodWhileBody(b,w,decWhile,n);if !k{return nil,false}
 fields,k:=sourceParsedWhileFields(w);if !k{return nil,false}
 pos:=w.Pos()
 marked:=sourceNewMethodTransformed()
 info,k:=sourcePluginMakeInfoPair(marked,w.Info(),sourcePrettyRenderDecreases);if !k{return nil,false}
 newWhile,k:=newSourceParsedWhile(fields.cond,fields.invs,body,pos,info,w.ErrT());if !k{return nil,false}
 // Original Seq() ++ terminationCheck (non-List Option) then :+.
 prefix:=sourcewriterlist.Nil[Stmt]()
 used:=false
 stmts,k:=sourcewriterlist.FromIteratorQualified(func()(Stmt,bool,bool){
   if !prefix.IsEmpty(){v:=sourcewriterlist.Head(prefix);prefix=sourcewriterlist.DropOne(prefix);return v,true,true}
   if !used{used=true;if entry.IsDefined(){return entry.Get(),true,true}}
   return nil,false,true
 });if !k{return nil,false}
 stmts=sourcewriterlist.AppendOne(stmts,Stmt(newWhile))
 _=tr // composed trait owner retained; no native strategy fallback.
 return sourceTerminationProofSeqn(stmts,sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos)
}

func sourceWhileAppendStmt(v SourceDomainSeq[Stmt],s Stmt)(SourceDomainSeq[Stmt],bool){
 if !v.known()||!sourcePureFunctionNodeOwned(s){return SourceDomainSeq[Stmt]{},false}
 if v.list.Known(){return SourceDomainSeqList(sourcewriterlist.AppendOne(v.list,s)),true}
 r,k:=sourcewritervec.AppendOne(v.vector,s);return SourceDomainSeqVector(r),k
}
