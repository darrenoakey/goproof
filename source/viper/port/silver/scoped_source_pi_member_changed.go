// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.scala changed primary + independent second
// arguments, selected Predicate, Domain, DomainAxiom constructors.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourcePIMemberSeq[A any](v any)(SourceDomainSeq[A],bool){
 if a,k:=v.(sourcewriterlist.List[A]);k&&a.Known(){return SourceDomainSeqList(a),true}
 if a,k:=v.(sourcewritervec.SourceWriterEffectVector[A]);k&&a.Known(){return SourceDomainSeqVector(a),true}
 return SourceDomainSeq[A]{},false
}
func sourcePIMemberChanged(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 if !mapped.Known(){return nil,false}
 slots,k:=sourcePIMemberPrimarySlots(n);if !k||mapped.Len()!=len(slots){return nil,false}
 switch n.(type){case *Predicate,*Domain,*NamedDomainAxiom,*AnonymousDomainAxiom:default:return nil,false}
 _=RewritableObj.primaryConstructors(n)
 initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
 var metadata sourcewriterlist.List[any]
 switch x:=n.(type){
 case *NamedDomainAxiom:metadata=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.DomainName(),x.ErrT())
 case *AnonymousDomainAxiom:metadata=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.DomainName(),x.ErrT())
 default:
   raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
   pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
   metadata=sourcewriterlist.Literal[any](pos,info,errT)
 }
 all:=sourcewriterlist.Concat(mapped,metadata);a:=all.Values()
 base:=len(slots)
 if len(a)!=base+3&&len(a)!=base+4{return nil,false}
 pos,k:=a[base].(Position);if !k{return nil,false};info,k:=a[base+1].(Info);if !k{return nil,false}
 errT,k:=a[len(a)-1].(ErrorTrafo);if !k{return nil,false}
 switch n.(type){
 case *Predicate:
   name,k:=a[0].(string);if !k{return nil,false}
   args,k:=sourcePIMemberSeq[*LocalVarDecl](a[1]);if !k{return nil,false}
   body,k:=a[2].(sourceoption.Option[Exp]);if !k||!body.Known(){return nil,false}
   if args.list.Known(){return newSourceParsedPredicate(name,args.list,body,false,pos,info,errT)}
   return ScopedSourceNewPredicate(name,ScopedSourcePredicateFields{Args:args.vector,Body:body},pos,info,errT)
 case *Domain:
   name,k:=a[0].(string);if !k{return nil,false}
   funcs,k:=sourcePIMemberSeq[*DomainFunc](a[1]);if !k{return nil,false}
   axioms,k:=sourcePIMemberSeq[DomainAxiom](a[2]);if !k{return nil,false}
   params,k:=sourcePIMemberSeq[*TypeVar](a[3]);if !k{return nil,false}
   interpretations,k:=a[4].(sourceoption.Option[*sourceInterpretationMap]);if !k||!interpretations.Known()||interpretations.IsDefined(){return nil,false}
   if funcs.list.Known()&&axioms.list.Known()&&params.list.Known(){return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:funcs.list,Axioms:axioms.list,TypVars:params.list},interpretations,pos,info,errT)}
   if original,ok:=n.(*Domain);ok&&ScopedSourceDomainVectorMarked(original)&&funcs.vector.Known()&&axioms.vector.Known()&&params.list.Known()&&params.list.IsEmpty(){return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:funcs.vector,Axioms:axioms.vector},pos,info,errT)}
   return NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:funcs,Axioms:axioms,TypVars:params},pos,info,errT)
 case *NamedDomainAxiom:
   name,k:=a[0].(string);if !k{return nil,false};exp,k:=a[1].(Exp);if !k||!sourcePureFunctionNodeOwned(exp){return nil,false}
   domain,k:=a[base+2].(string);if !k{return nil,false};v:=NewNamedDomainAxiom(name,exp,pos,info,domain,errT);return v,sourceMixedDomainAxiomKnown(v)
 case *AnonymousDomainAxiom:
   exp,k:=a[0].(Exp);if !k||!sourcePureFunctionNodeOwned(exp){return nil,false}
   domain,k:=a[base+2].(string);if !k{return nil,false};v:=NewAnonymousDomainAxiom(exp,pos,info,domain,errT);return v,sourceMixedDomainAxiomKnown(v)
 }
 return nil,false
}
