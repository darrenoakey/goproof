// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala67–86. Actual empty ordered collection paths only.
// Source callbacks are not executed; positive declarations remain held.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"

type sourceRecorderConstrainedPair struct{variable *Var;constraint Term}
type sourceRecorderMergeSymbolWitness struct{
 self *sourceRecorderMergeSymbolWitness
 factories *sourceSelectedFactoryWitness
 decls *sourceBuiltinOrderedWitness[Decl]
 functions *sourceBuiltinOrderedWitness[Function]
 constrained *sourceBuiltinOrderedWitness[*sourceRecorderConstrainedPair]
 inverses *sourceBuiltinOrderedWitness[*InverseFunctions]
 macros *sourceBuiltinOrderedWitness[*MacroDecl]
 snapshots *sourceBuiltinOrderedWitness[*SnapshotMapDefinition]
 perms *sourceBuiltinOrderedWitness[*PermMapDefinition]
}
func(w *sourceRecorderMergeSymbolWitness)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.decls.known()&&w.functions.known()&&w.constrained.known()&&w.inverses.known()&&w.macros.known()&&w.snapshots.known()&&w.perms.known()}
// Original strict map and strict flatMap share builder-before-iterator
// control path for actual empty receiver. No transformation is invoked.
func sourceRecorderMapEmpty[A any](token any,src *sourceBuiltinOrderedWitness[A],dst *sourceBuiltinOrderedWitness[Decl],known func(any)bool)(*sourceBuiltinOrderedSet[Decl],bool){
 s,k:=sourceBuiltinOrderedRetainedEmpty(token,src,known);if !k||!dst.known()||!dst.module(){return nil,false}
 b,k:=sourceBuiltinOrderedNewBuilder(dst);if !k{return nil,false}
 it,k:=s.iterator();if !k{return nil,false}
 more,k:=it.hasNext();if !k||more{return nil,false}
 return b.result()
}
func sourceRecorderMergeSymbols(p *sourceRecorderHandlerMergePending,additional sourcewriterlist.List[Decl],w *sourceRecorderMergeSymbolWitness)bool{
 if p==nil||p.self!=p||p.owner==nil||p.symbolsStarted||!w.known()||!additional.Known()||!additional.IsEmpty(){return false}
 o:=p.owner
 if o.base==nil||o.base.sourceRecorderHandler!=o||!o.mergeStarted{return false}
 var first any;var known func(any)bool
 if p.recorder!=nil&&p.noop==nil{
  if !sourceActualRecorderKnown(p.recorder)||o.self!=p.recorder.sourceActualRecorder.data.data{return false}
  r:=p.recorder.sourceActualRecorder;first=r.sets[0];known=r.w.setKnown
 }else if p.noop!=nil&&p.recorder==nil{
  if !sourceNoopRecorderKnown(p.noop){return false}
  data,k:=o.self.(*PredicateData);if !k||data==nil||data.sourcePredicateData==nil||data.sourcePredicateData.self!=data||o.base!=&data.FunctionRecorderHandlerBase{return false}
  r:=p.noop.sourceNoop;first=r.sets[0]
  known=func(v any)bool{same,k:=r.w.empty.same(first,v);return k&&same}
 }else{return false}
 same,k:=o.witness.same(o.freshSymbolsAcrossAllPhases,first);if !k||!same{return false}
 p.symbolsStarted=true
 // Original left collection occurrence before each independent RHS.
 // Actual canonical source owner is retained on every empty concat.
 left:=func()(*sourceBuiltinOrderedSet[Decl],bool){return sourceBuiltinOrderedRetainedEmpty(o.freshSymbolsAcrossAllPhases,w.decls,known)}
 appendMapped:=func(before,rhs *sourceBuiltinOrderedSet[Decl])bool{
  out,k:=sourceBuiltinOrderedConcat(before,rhs);if !k||out!=before{return false}
  o.freshSymbolsAcrossAllPhases=out.canonical;return true
 }
 before,k:=left();if !k||!sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return false}
 rhs,k:=sourceRecorderMapEmpty(o.freshPathSymbols,w.functions,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k{return false}
 rhs,k=sourceRecorderMapEmpty(o.freshConstrainedVars,w.constrained,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k||!sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return false}
 rhs,k=sourceRecorderMapEmpty(o.freshSnapshots,w.functions,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k{return false}
 rhs,k=sourceRecorderMapEmpty(o.freshFieldInvs,w.inverses,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k{return false}
 // Original covariant macro suffix actual iterator; empty case retains
 // captured left identity with no synthetic MacroDecl-to-Decl conversion.
 macros,k:=sourceBuiltinOrderedRetainedEmpty(o.freshMacros,w.macros,known);if !k{return false}
 it,k:=macros.iterator();if !k{return false};more,k:=it.hasNext();if !k||more{return false}
 o.freshSymbolsAcrossAllPhases=before.canonical
 before,k=left();if !k{return false}
 rhs,k=sourceRecorderMapEmpty(o.freshFvfsAndDomains,w.snapshots,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k{return false}
 rhs,k=sourceRecorderMapEmpty(o.freshPermMaps,w.perms,w.decls,known);if !k||!appendMapped(before,rhs){return false}
 before,k=left();if !k{return false}
 li,k:=sourcewriterlist.NewSourceListIterator(additional);if !k{return false};more,k=li.HasNext();if !k||more{return false}
 o.freshSymbolsAcrossAllPhases=before.canonical
 p.symbolsComplete=true
 return true
}
