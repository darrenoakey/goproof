// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PredicateSnapGenerator.scala setup, Program.scala305–313,
// and Visitor.scala15–21. Actual selected source AST receiver operations.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func ScopedSourceSiliconPredicateSnapVisit(program *Program,visit func(*PredicateAccess,string,*Predicate)bool)bool{
 if _,k:=ScopedSourceProgramFieldsOf(program);!k||visit==nil{return false}
 return sourceProgramPreorder(program,func(n Node)bool{
  // Original separate PF isDefinedAt and apply pattern.
  if _,match:=n.(*PredicateAccess);!match{return true}
  access,k:=n.(*PredicateAccess);if !k{return false}
  if _,k:=sourceProgramPredicateAppArgs(access);!k{return false}
  predname:=access.PredicateName()
  // Original program.findPredicate delegates to optional source lookup,
  // Some returns actual member; missing diagnostic path held.
  program.PredicatesByName()
  found:=sourceProgramNameGet(&program.sourceProgram.predicatesNames,predname);if found.IsEmpty(){return false}
  return visit(access,predname,found.Get())
 },make(map[Node]bool))
}
func ScopedSourceSiliconPredicateSnapBody(pred *Predicate)(sourceoption.Option[Exp],bool){
 _,body,k:=sourceProgramPredicateCallFields(pred);return body,k
}
func ScopedSourceSiliconPredicateSnapMapFormals[V any](pred *Predicate,f func(*LocalVarDecl)(V,bool))(SourceDomainSeq[V],bool){
 args,_,k:=sourceProgramPredicateCallFields(pred);if !k||f==nil{return SourceDomainSeq[V]{},false}
 return sourceLibrarySeqMap(args,f)
}
func ScopedSourceSiliconPredicateSnapName(pred *Predicate)(string,bool){
 if _,_,k:=sourceProgramPredicateCallFields(pred);!k{return "",false}
 return pred.Name(),true
}
// Selected actual List source family only, returns the same cell.
func ScopedSourceSiliconDomainSeqList[A any](v SourceDomainSeq[A])(sourcewriterlist.List[A],bool){
 if !v.known()||!v.list.Known(){return sourcewriterlist.List[A]{},false};return v.list,true
}
func ScopedSourceSiliconDomainSeqVector[A any](v SourceDomainSeq[A])(sourcewritervec.SourceWriterEffectVector[A],bool){
 if !v.known()||!v.vector.Known(){return sourcewritervec.SourceWriterEffectVector[A]{},false};return v.vector,true
}
