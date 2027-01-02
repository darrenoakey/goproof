// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala203–239 selected actual empty nested definitions,
// retained recorder handler sets and actual strict ordered builders.
package silicon

type sourceFunctionNestedAxiomsWitness struct{
 self *sourceFunctionNestedAxiomsWitness
 symbols *sourceRecorderMergeSymbolWitness
 ids *sourceBuiltinOrderedWitness[Identifier]
 terms *sourceBuiltinOrderedWitness[Term]
 config func()(*Config,bool)
 dependencyEnabled func(*Config)(bool,bool)
}
func(w *sourceFunctionNestedAxiomsWitness)known()bool{return w!=nil&&w.self==w&&w.symbols.known()&&w.ids.known()&&w.terms.known()&&w.config!=nil&&w.dependencyEnabled!=nil}
// Actual same strict map/flatMap/filter builder path when the source
// iterator is empty. No callback invocation or synthetic value.
func sourceNestedEmptyMap[A,B any](token any,src *sourceBuiltinOrderedWitness[A],dst *sourceBuiltinOrderedWitness[B],known func(any)bool)(*sourceBuiltinOrderedSet[B],bool){
 s,k:=sourceBuiltinOrderedRetainedEmpty(token,src,known);if !k||!dst.known()||!dst.module(){return nil,false}
 b,k:=sourceBuiltinOrderedNewBuilder(dst);if !k{return nil,false}
 it,k:=s.iterator();if !k{return nil,false}
 more,k:=it.hasNext();if !k||more{return nil,false}
 return b.result()
}
func sourceFunctionGenerateNestedEmpty(data *FunctionData,w *sourceFunctionNestedAxiomsWitness)(*sourceBuiltinOrderedSet[Term],bool){
 if !(sourceFunctionDataPhaseOneKnown(data)||sourceFunctionDataPhaseTwoKnown(data))||!w.known(){return nil,false}
 o:=data.FunctionRecorderHandlerBase.sourceRecorderHandler
 advance:=data.sourceFunctionPrefix.axioms.firstAdvance
 if sourceFunctionDataPhaseTwoKnown(data){advance=data.sourceFunctionPrefix.axioms.secondAdvance}
 recorder:=advance.recorder
 if !sourceActualRecorderKnown(recorder)||o==nil{return nil,false}
 known:=recorder.sourceActualRecorder.w.setKnown
 // Original freshSymbolsAcrossAllPhases.map(_.id) completes before
 // first freshFieldInvs access; its actual retained empty result is
 // a Set[Identifier], no synthetic map projection.
 fresh,k:=sourceNestedEmptyMap(o.freshSymbolsAcrossAllPhases,w.symbols.decls,w.ids,known);if !k||!fresh.known(){return nil,false}
 // Original left-associated strict ++ and independent flatMap/map
 // factories. Every empty RHS still constructs its actual builder.
 nested,k:=sourceNestedEmptyMap(o.freshFieldInvs,w.symbols.inverses,w.terms,known);if !k{return nil,false}
 fvf,k:=sourceNestedEmptyMap(o.freshFvfsAndDomains,w.symbols.snapshots,w.terms,known);if !k{return nil,false}
 nested,k=sourceBuiltinOrderedConcat(nested,fvf);if !k{return nil,false}
 pm,k:=sourceNestedEmptyMap(o.freshPermMaps,w.symbols.perms,w.terms,known);if !k{return nil,false}
 nested,k=sourceBuiltinOrderedConcat(nested,pm);if !k{return nil,false}
 constrained,k:=sourceNestedEmptyMap(o.freshConstrainedVars,w.symbols.constrained,w.terms,known);if !k{return nil,false}
 nested,k=sourceBuiltinOrderedConcat(nested,constrained);if !k{return nil,false}
 constraints,k:=sourceBuiltinOrderedRetainedEmpty(o.freshConstraints,w.terms,known);if !k{return nil,false}
 nested,k=sourceBuiltinOrderedConcat(nested,constraints);if !k{return nil,false}
 // Original independent current Verifier.config, disabled analysis.
 cfg,k:=w.config();if !k||cfg==nil||cfg!=data.config{return nil,false}
 enabled,k:=w.dependencyEnabled(cfg);if !k||enabled{return nil,false}
 // Original filter uses newSpecificBuilder before iterator even for
 // empty receiver; warning/report/free-variable closure not applied.
 return sourceNestedEmptyMap(nested.canonical,w.terms,w.terms,known)
}
