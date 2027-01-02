// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original MaskHeapFunctionsContributor selected actual false config
// branch with canonical erased empty ordered sort owner and Seq blocks.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMaskPreambleEffects struct{
 self *sourceMaskPreambleEffects
 owner *sourceQPPreambleOwner
 verifierConfig func()(*Config,bool)
 maskMode func(*Config)(bool,bool)
 wrappers *sourceSortWrapperEmitEffects
}
func(w *sourceMaskPreambleEffects)known(x *MaskHeapFunctionsContributor)bool{
 return x!=nil&&sourceQPPreambleKnown(x,x.sourceQP)&&w!=nil&&w.self==w&&w.owner==x.sourceQP&&w.verifierConfig!=nil&&w.maskMode!=nil&&w.wrappers!=nil
}
func sourceMaskPreambleEmpty(o *sourceQPPreambleOwner)bool{
 return o!=nil&&!o.wandHeapsRequired&&o.fields.known()&&o.fields.elements.size==0&&o.predicates.known()&&o.predicates.elements.size==0&&o.heap.known()&&o.heap.elements.size==0&&o.sorts.known()&&o.sorts.elements.size==0&&o.declarations.Known()&&o.declarations.IsEmpty()&&o.axioms.Known()&&o.axioms.IsEmpty()
}
func sourceMaskPreambleAnalyze(x *MaskHeapFunctionsContributor,p *silver.Program,w *sourceMaskPreambleEffects)bool{
 if !w.known(x)||p==nil||!sourceMaskPreambleEmpty(w.owner){return false}
 // Original Verifier.config independent getter, not captured ctor
 // config. True branch not selected, and no field mutation on false.
 c,k:=w.verifierConfig();if !k||c==nil{return false};enabled,k:=w.maskMode(c);return k&&!enabled
}
func sourceMaskPreambleSorts(x *MaskHeapFunctionsContributor,w *sourceMaskPreambleEffects)(*sourceBuiltinOrderedSet[Sort],bool){
 if !w.known(x)||!sourceMaskPreambleEmpty(w.owner){return nil,false};o:=w.owner
 // Actual collectedSorts ++ predicateSorts captures covariant left
 // receiver then actual suffix iterator. Since empty right, original
 // result is exact left erased owner, not new Set or native projection.
 left,right:=o.heap,o.sorts
 it,k:=right.iterator();if !k{return nil,false};more,k:=it.hasNext();if !k||more{return nil,false}
 same,k:=o.w.sorts.same(left.canonical,right.canonical);if !k||!same{return nil,false}
 // Existing separately qualified typed view of SAME erased owner.
 return right,true
}
func sourceMaskPreambleDeclareSorts(x *MaskHeapFunctionsContributor,sink *DefaultAllProversT,w *sourceMaskPreambleEffects)bool{
 if sink==nil||sink.Self()!=sink||!w.known(x)||!w.wrappers.known(sink.mainVerifier){return false}
 sorts,k:=sourceMaskPreambleSorts(x,w);if !k{return false}
 // Original inherited foreach actual empty iterator, no declaration.
 return sorts.foreach(func(Sort)bool{return false})
}
func sourceMaskPreambleEmit(x *MaskHeapFunctionsContributor,sink *DefaultAllProversT,w *sourceMaskPreambleEffects,axioms bool)bool{
 if sink==nil||sink.Self()!=sink||!w.known(x)||!w.wrappers.known(sink.mainVerifier)||!sourceMaskPreambleEmpty(w.owner){return false}
 o:=w.owner;blocks:=o.declarations;if axioms{blocks=o.axioms}
 // Original emitPreambleLines one reference varargs; complete
 // actual strict ArraySeq.flatten then separate actual foreach.
 outer,k:=sourcearrayseq.WrapSourceRefOne(blocks,o.w.wrap);if !k{return false}
 result,k:=sourcearrayseq.FlatMapListStrict(outer,o.w.untaggedFactory,func(l sourcewriterlist.List[*sourceQPPreambleBlock])(sourcewriterlist.List[*sourceQPPreambleBlock],bool){return l,l.Known()});if !k{return false}
 return sourcearrayseq.ForeachSourceIterator(result,func(*sourceQPPreambleBlock)bool{return false})
}
