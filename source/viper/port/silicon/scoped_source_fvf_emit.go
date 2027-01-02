// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual retained FVF source declarations/axioms and original
// varargs ArraySeq flatten, then independent foreach comment and emit.
package silicon
import("gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFVFBlockIterable struct{list sourcewriterlist.List[*sourceQPPreambleBlock];ordered *sourceBuiltinOrderedSet[*sourceQPPreambleBlock]}
func(v sourceFVFBlockIterable)known()bool{return (v.list.Known()&&v.ordered==nil)||(!v.list.Known()&&v.ordered.known())}
type sourceFVFEmitEffects struct{
 self *sourceFVFEmitEffects
 owner *sourceQPPreambleOwner
 blocks *sourceFVFBlockEffects
 wrappers *sourceSortWrapperEmitEffects
 factories *sourceSelectedFactoryWitness
 wrap func(sourceFVFBlockIterable)bool
}
func(w *sourceFVFEmitEffects)known(x *DefaultFieldValueFunctionsContributor,p *DefaultAllProversT)bool{
 return x!=nil&&p!=nil&&p.Self()==p&&w!=nil&&w.self==w&&w.owner==x.sourceQP&&w.blocks.known(x)&&w.wrappers.known(p.mainVerifier)&&w.factories.known()&&w.wrap!=nil
}
func sourceFVFDeclareSorts(x *DefaultFieldValueFunctionsContributor,sink *DefaultAllProversT,w *sourceFVFEmitEffects)bool{
 if !w.known(x,sink){return false}
 return x.sourceQP.fvf.foreach(func(s *FieldValueFunction)bool{
  if !sourceSelectedFactoryModule(SortDeclObj,w.factories){return false}
  d,k:=sourceSortDeclApply(SortDeclObj,s,w.factories);return k&&sourceAllProversDeclare(sink,d,w.wrappers)
 })
}
func sourceFVFGetSorts(x *DefaultFieldValueFunctionsContributor)(sourceMainSortIterable,bool){
 if x==nil||!sourceQPPreambleKnown(x,x.sourceQP){return sourceMainSortIterable{},false}
 return sourceMainSortIterable{fvf:x.sourceQP.fvf},true
}
func sourceFVFEmitBlocks(x *DefaultFieldValueFunctionsContributor,sink *DefaultAllProversT,w *sourceFVFEmitEffects,axioms bool)bool{
 if !w.known(x,sink){return false};return sourceQPPreambleEmitBlocks(w.owner,sink,w.wrappers,w.wrap,axioms)
}
func sourceQPPreambleEmitBlocks(o *sourceQPPreambleOwner,sink *DefaultAllProversT,wrappers *sourceSortWrapperEmitEffects,wrap func(sourceFVFBlockIterable)bool,axioms bool)bool{
 if o==nil||!sourceQPPreambleKnown(o.self,o)||sink==nil||sink.Self()!=sink||!wrappers.known(sink.mainVerifier)||wrap==nil{return false}
 // Actual original collected Iterable slot: before analyze/reset
 // canonical Seq/List, after generate concrete ordered set.
 var blocks sourceFVFBlockIterable
 if axioms{if o.generatedAxioms!=nil{blocks.ordered=o.generatedAxioms}else{blocks.list=o.axioms}}else{if o.generatedDeclarations!=nil{blocks.ordered=o.generatedDeclarations}else{blocks.list=o.declarations}}
 if !blocks.known(){return false}
 outer,k:=sourcearrayseq.WrapSourceRefOne(blocks,wrap);if !k{return false}
 flattened,k:=sourcearrayseq.FlatMapIteratorStrict(outer,o.w.untaggedFactory,func(v sourceFVFBlockIterable)(func()(bool,bool),func()(*sourceQPPreambleBlock,bool),bool){
  if !v.known(){return nil,nil,false}
  if v.list.Known(){it,k:=sourcewriterlist.NewSourceListIterator(v.list);if !k{return nil,nil,false};return it.HasNext,it.Next,true}
  it,k:=v.ordered.iterator();if !k{return nil,nil,false};return it.hasNext,it.next,true
 });if !k{return false}
 return sourcearrayseq.ForeachSourceIterator(flattened,func(block *sourceQPPreambleBlock)bool{
  if !sourceFVFBlockKnown(block){return false}
  // Pattern extraction captures comment and declarations before
  // independent sink.comment thunk then actual emit Iterable.
  comment,lines:=block.comment,block.lines;static:=wrappers.preamble
  if !sourceAllProversComment(sink,func()(string,bool){return comment,true},static.comments){return false}
  d,k:=static.comments.decider(sink.mainVerifier);if !k||d==nil{return false};p,k:=static.comments.prover(d);if !k||p==nil||!static.emit(p,lines){return false}
  manager,k:=static.comments.poolManager(sink.mainVerifier);if !k||manager==nil{return false};pooled,k:=static.comments.pooled(manager);return k&&pooled!=nil&&static.emit(pooled,lines)
 })
}
