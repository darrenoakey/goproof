// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultFieldValueFunctionsContributor analyze's complete
// retained field collection and actual collectedSorts strict map.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFVFAnalyzeEffects struct{
 self *sourceFVFAnalyzeEffects
 owner *sourceQPPreambleOwner
 symbol *sourceSymbolSortFactory
 identifier *sourceIdentifierModuleWitness
 fvfCompanion func()bool
}
func(w *sourceFVFAnalyzeEffects)known(x *DefaultFieldValueFunctionsContributor)bool{
 return x!=nil&&sourceQPPreambleKnown(x,x.sourceQP)&&w!=nil&&w.self==w&&w.owner==x.sourceQP&&w.symbol.known(w.owner.symbol)&&w.identifier.known()&&w.fvfCompanion!=nil
}
func sourceFVFConcatFields(left *sourceBuiltinOrderedSet[*silver.Field],right silver.SourceDomainSeq[*silver.Field])(*sourceBuiltinOrderedSet[*silver.Field],bool){
 if !left.known(){return nil,false}
 // StrictOptimizedSetOps.concat original receiver coll then actual
 // suffix.iterator and ordered incl preserving duplicate identity.
 if l,k:=silver.ScopedSourceSiliconDomainSeqList(right);k {
  it,k:=sourcewriterlist.NewSourceListIterator(l);if !k{return nil,false}
  for{more,k:=it.HasNext();if !k{return nil,false};if !more{return left,true};v,k:=it.Next();if !k{return nil,false};left,k=left.incl(v);if !k{return nil,false}}
 }
 v,k:=silver.ScopedSourceSiliconDomainSeqVector(right);if !k{return nil,false}
 // Vector0 actual canonical empty iterator; positive fitting Vector1.
 if v.Len()==0{return left,true}
 it,k:=sourcewritervec.NewSourceFittingVectorIterator(v);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{return left,true};f,k:=it.Next();if !k{return nil,false};left,k=left.incl(f);if !k{return nil,false}}
}
func sourceFVFAnalyzeFieldsAndSorts(x *DefaultFieldValueFunctionsContributor,program *silver.Program,w *sourceFVFAnalyzeEffects)bool{
 if !w.known(x)||program==nil{return false};o:=x.sourceQP
 if !silver.ScopedSourceSiliconFVFVisit(program,func(deferred func()(*silver.Field,bool))bool{
  // Original collectedFields receiver capture before acc.loc.field.
  current:=o.fields;f,k:=deferred();if !k{return false};r,k:=current.incl(f);if !k{return false};o.fields=r;return true
 },func(deferred func()(silver.SourceDomainSeq[*silver.Field],bool))bool{
  // Independent complete fieldAccesses.map before concat on captured
  // receiver, not a flattened native collection.
  current:=o.fields;seq,k:=deferred();if !k{return false};r,k:=sourceFVFConcatFields(current,seq);if !k{return false};o.fields=r;return true
 }){return false}
 // Original actual InsertionOrderedSet map retains that concrete
 // family; per-field companion before independent converter and name.
 sorts,k:=sourceBuiltinOrderedMap(o.fields,o.w.fvf,func(f *silver.Field)(*FieldValueFunction,bool){
  if !silver.ScopedSourceSiliconQuantifiedFieldKnown(f)||!w.fvfCompanion(){return nil,false}
  converter:=o.symbol
  s,k:=sourceSymbolConverterToSort(converter,f.Typ(),w.symbol);if !k{return nil,false};name:=f.Name()
  // Original fresh case-class primary object, eager Identifier
  // companion before its interpolated String argument.
  v:=&FieldValueFunction{codomainSort:s,fieldName:name}
  module,k:=sourceIdentifierModule(w.identifier);if !k{return nil,false}
  id,k:=sourceIdentifierApply(module,"FVF["+name+"]",w.identifier);if !k{return nil,false}
  sort,k:=sourceAttachCompositeSort(v,&v.sortBase,"FieldValueFunction",id,s,nil,name);if !k||sort!=v{return nil,false};return v,true
 });if !k{return false};o.fvf=sorts
 return true // constructor-selected preamble block generation follows separately
}
