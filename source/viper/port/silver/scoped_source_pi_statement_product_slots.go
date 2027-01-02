// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Statement.scala first-list fields, selected actual source
// owners for call, sequence, labels, resource statements.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourcePIStatementPrimarySlots(n Node)([]any,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *Seqn:
   if x.sourceTerminationSeqn!=nil{o,k:=sourceTerminationSeqnFields(x);if !k{return nil,false};ss,k:=sourcePISequenceSlot(o.fields.statements);if !k{return nil,false};d,k:=sourcePISequenceSlot(o.fields.declarations);if !k{return nil,false};return []any{ss,d},true}
   ss,decls,k:=sourceGeneratedSeqnScopeFields(x);if !k{return nil,false}
   d,k:=sourcePISequenceSlot(decls);if !k{return nil,false}
   return []any{ss,d},true
 case *NewStmt:
   o,k:=sourceNewStmtListFields(x);if !k{return nil,false}
   return []any{x.Lhs(),o.fields},true
 case *MethodCall:
   args,targets,k:=sourceProgramMethodActualFields(x);if !k{return nil,false}
   a,k:=sourcePISequenceSlot(args);if !k{return nil,false};t,k:=sourcePISequenceSlot(targets);if !k{return nil,false}
   return []any{x.MethodName(),a,t},true
 case *LocalVarAssign:return []any{x.Lhs(),x.Rhs()},true
 case *FieldAssign:return []any{x.Lhs(),x.Rhs()},true
 case *Fold:return []any{x.Acc()},true
 case *Unfold:return []any{x.Acc()},true
 case *Package:return []any{x.Wand(),x.ProofScript()},true
 case *Apply:return []any{x.Exp()},true
 case *Label:
   if sourceGeneratedLabelMarked(x){invs,k:=sourceGeneratedLabelInvs(x);if !k{return nil,false};v,k:=sourcePISequenceSlot(invs);if !k{return nil,false};return []any{x.Name(),v},true}
   invs,k:=sourceParsedLabelFields(x);if !k{return nil,false}
   return []any{x.Name(),invs},true
 case *Goto:return []any{x.Target()},true
 case *Quasihavoc:
   o,k:=sourceParsedHavocFields(x);if !k{return nil,false};return []any{o.lhs,x.Exp()},true
 case *Quasihavocall:
   o,k:=sourceParsedHavocFields(x);if !k{return nil,false};return []any{o.vars,o.lhs,x.Exp()},true
 case *Result:return []any{x.Typ()},true
 }
 return nil,false
}
func sourcePIStatementListView(v any)(sourcewriterlist.List[any],bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*LocalVar]:return sourcewriterlist.CovariantView[*LocalVar,any](x)
 }
 return sourcewriterlist.List[any]{},false
}
func sourcePIStatementVectorView(v any)(sourcewritervec.SourceWriterEffectVector[any],bool){
 switch x:=v.(type){
 case sourcewritervec.SourceWriterEffectVector[*LocalVar]:return sourcewritervec.CovariantView[*LocalVar,any](x)
 case sourcewritervec.SourceWriterEffectVector[Stmt]:return sourcewritervec.CovariantView[Stmt,any](x)
 case sourcewritervec.SourceWriterEffectVector[Declaration]:return sourcewritervec.CovariantView[Declaration,any](x)
 }
 return sourcewritervec.SourceWriterEffectVector[any]{},false
}
func sourcePIStatementSlotMatches(v,raw any)(bool,bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*LocalVar]:a,k:=raw.([]*LocalVar);return k&&sourceProgramListMatches(x,a),true
 case sourcewritervec.SourceWriterEffectVector[*LocalVar]:a,k:=raw.([]*LocalVar);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourcewritervec.SourceWriterEffectVector[Stmt]:a,k:=raw.([]Stmt);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourcewritervec.SourceWriterEffectVector[Declaration]:a,k:=raw.([]Declaration);return k&&SourceDomainSeqVector(x).matches(a),true
 }
 return false,false
}
