// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala primary product slots, Rewritable.children.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourcePISequenceSlot[A any](s SourceDomainSeq[A])(any,bool){
 if !s.known(){return nil,false}
 if s.list.Known(){return s.list,true}
 return s.vector,true
}
func sourcePIMemberPrimarySlots(n Node)([]any,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *Domain:
   f,o,k:=scopedSourceDomainFields(x);if !k||!o.Known()||!o.IsEmpty(){return nil,false}
   funcs,k:=sourcePISequenceSlot(f.Functions);if !k{return nil,false}
   axioms,k:=sourcePISequenceSlot(f.Axioms);if !k{return nil,false}
   params,k:=sourcePISequenceSlot(f.TypVars);if !k{return nil,false}
   return []any{x.Name(),funcs,axioms,params,o},true
 case *DomainFunc:
   if !scopedSourceDomainFuncKnown(x){return nil,false};o:=x.sourceDomainFunc
   // Original primary Seq erased view, not new collection.
   var args any
   if o.parsed{v,k:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,AnyLocalVarDecl](o.parsedArgs);if !k{return nil,false};args=v
   }else if o.vector{v,k:=sourcewritervec.CovariantView[*LocalVarDecl,AnyLocalVarDecl](o.arguments);if !k{return nil,false};args=v
   }else{v,k:=sourcewriterlist.CovariantView[*LocalVarDecl,AnyLocalVarDecl](o.listArgs);if !k{return nil,false};args=v}
   return []any{x.Name(),args,x.Typ(),o.unique,o.interpretation},true
 case *Predicate:
   f,body,k:=sourceProgramPredicateCallFields(x);if !k{return nil,false}
   args,k:=sourcePISequenceSlot(f);if !k{return nil,false}
   return []any{x.Name(),args,body},true
 case *NamedDomainAxiom:
   if !sourceMixedDomainAxiomKnown(x){return nil,false}
   return []any{x.Name(),x.Exp()},true
 case *AnonymousDomainAxiom:
   if !sourceMixedDomainAxiomKnown(x){return nil,false}
   return []any{x.Exp()},true
 case *TypeVar:return []any{x.Name()},true
 case *UnnamedLocalVarDecl:return []any{x.Typ()},true
 }
 return nil,false
}
func sourcePIMemberListView(v any)(sourcewriterlist.List[any],bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*DomainFunc]:return sourcewriterlist.CovariantView[*DomainFunc,any](x)
 case sourcewriterlist.List[DomainAxiom]:return sourcewriterlist.CovariantView[DomainAxiom,any](x)
 case sourcewriterlist.List[*TypeVar]:return sourcewriterlist.CovariantView[*TypeVar,any](x)
 case sourcewriterlist.List[AnyLocalVarDecl]:return sourcewriterlist.CovariantView[AnyLocalVarDecl,any](x)
 }
 return sourcePIExpressionListView(v)
}
func sourcePIMemberVectorView(v any)(sourcewritervec.SourceWriterEffectVector[any],bool){
 switch x:=v.(type){
 case sourcewritervec.SourceWriterEffectVector[*DomainFunc]:return sourcewritervec.CovariantView[*DomainFunc,any](x)
 case sourcewritervec.SourceWriterEffectVector[DomainAxiom]:return sourcewritervec.CovariantView[DomainAxiom,any](x)
 case sourcewritervec.SourceWriterEffectVector[*TypeVar]:return sourcewritervec.CovariantView[*TypeVar,any](x)
 case sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]:return sourcewritervec.CovariantView[AnyLocalVarDecl,any](x)
 }
 return sourcePIExpressionVectorView(v)
}
func sourcePIMemberSlotMatches(v,raw any)(bool,bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*DomainFunc]:a,k:=raw.([]*DomainFunc);return k&&sourceProgramListMatches(x,a),true
 case sourcewriterlist.List[DomainAxiom]:a,k:=raw.([]DomainAxiom);return k&&sourceProgramListMatches(x,a),true
 case sourcewriterlist.List[*TypeVar]:a,k:=raw.([]*TypeVar);return k&&sourceProgramListMatches(x,a),true
 case sourcewriterlist.List[AnyLocalVarDecl]:a,k:=raw.([]AnyLocalVarDecl);return k&&sourceProgramListMatches(x,a),true
 case sourcewritervec.SourceWriterEffectVector[*DomainFunc]:a,k:=raw.([]*DomainFunc);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourcewritervec.SourceWriterEffectVector[DomainAxiom]:a,k:=raw.([]DomainAxiom);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourcewritervec.SourceWriterEffectVector[*TypeVar]:a,k:=raw.([]*TypeVar);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]:a,k:=raw.([]AnyLocalVarDecl);return k&&SourceDomainSeqVector(x).matches(a),true
 case sourceoption.Option[*sourceInterpretationMap]:a,k:=raw.(rt.Option[rt.Map[string,string]]);return k&&sourceInterpretationOptionMatches(a,x),true
 case sourceoption.Option[string]:a,k:=raw.(rt.Option[string]);return k&&sourceFrontendOptionMatches(x,a),true
 case bool:a,k:=raw.(bool);return k&&a==x,true
 }
 return false,false
}
