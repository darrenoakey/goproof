// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original MainVerifier lazy statefulSubcomponents and lifetime.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceMainLifecycleWitness struct{
 self *sourceMainLifecycleWitness;main *DefaultMainVerifierImpl
 listModule func()bool
 varargs func([16]silver.StatefulComponent)bool
 mask *sourceMaskHeapWitness
 recorders *sourceMultiRunRecordersWitness
 stopPool func(*DefaultVerificationPoolManager)(*sourceVerificationPoolStopEffects,bool)
}
func(w *sourceMainLifecycleWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&m!=nil&&w.listModule!=nil&&w.varargs!=nil&&w.mask.known()&&w.recorders.known()&&w.stopPool!=nil}
type sourceMainLifecycleOwner struct{
 main *DefaultMainVerifierImpl;w *sourceMainLifecycleWitness
 lazy rt.Lazy[sourcewriterlist.List[silver.StatefulComponent]]
 retained sourcewriterlist.List[silver.StatefulComponent]
 mask *MaskHeapSupporterT
 recorders *MultiRunRecordersT
 pool *DefaultVerificationPoolManager
}
func sourceMainBindLifecycle(m *DefaultMainVerifierImpl,w *sourceMainLifecycleWitness)bool{
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||!w.known(m)||m.sourceMain.lifecycle!=nil||!m.sourceMain.workers.known(m)||!m.sourceMain.poolNew.known(m){return false}
 m.sourceMain.lifecycle=&sourceMainLifecycleOwner{main:m,w:w};return true
}
func sourceMainStatefulKnown(o *sourceMainVerifierOwner,l *sourceMainLifecycleOwner,c silver.StatefulComponent)bool{
 if l==nil||!l.w.known(o.self)||l.main!=o.self{return false}
 switch x:=c.(type){
 case *Counter:return x==o.counter&&sourceCounterKnown(x)
 case *PredicateSnapGenerator:_,k:=sourcePredicateSnapFields(x);return x==o.snap&&k
 case *MaskHeapSupporterT:return x==l.mask&&sourceMaskHeapKnown(x)
 case *MultiRunRecordersT:return x==l.recorders&&sourceMultiRunRecordersKnown(x)
 case *DefaultVerificationPoolManager:return x==l.pool&&sourceVerificationPoolKnown(x)
 default:return sourceMainPreambleComponentKnown(o,c)
 }
}
func sourceMainStatefulComponents(o *sourceMainVerifierOwner,l *sourceMainLifecycleOwner)(sourcewriterlist.List[silver.StatefulComponent],bool){
 if l==nil||l.main!=o.self||!l.w.known(o.self){return sourcewriterlist.List[silver.StatefulComponent]{},false}
 x:=o.self;w:=l.w
 return l.lazy.GetQualified(func()(sourcewriterlist.List[silver.StatefulComponent],bool){
  no:=sourcewriterlist.List[silver.StatefulComponent]{}
  if !w.listModule(){return no,false}
  // Original all 16 independent getter/module occurrences before
  // actual lazy List factory argument collection.
  counter:=o.counter
  sequences:=x.SequencesContributor();sets:=x.SetsContributor();multisets:=x.MultisetsContributor();maps:=x.MapsContributor();domains:=x.DomainsContributor()
  fvf:=x.FieldValueFunctionsContributor()
  snap:=x.PredSnapGenerator();paw:=x.PredicateAndWandSnapFunctionsContributor()
  heap:=x.HeapFunctionsContributor()
  mask,k:=sourceMaskHeapModule(w.mask);if !k{return no,false};l.mask=mask
  wand:=x.MagicWandSnapFunctionsContributor()
  functions:=x.FunctionsSupporter();predicate:=x.PredicateSupporter()
  pool,k:=x.VerificationPoolManager().(*DefaultVerificationPoolManager);if !k{return no,false};l.pool=pool
  // Technical reciprocal teardown witness binding, no source call or
  // effect at this point; actual pool lifecycle called only below.
  stop,k:=w.stopPool(pool);if !k||!sourceVerificationPoolBindStop(pool,stop){return no,false}
  recorders,k:=sourceMultiRunRecordersModule(w.recorders);if !k{return no,false};l.recorders=recorders
  args:=[16]silver.StatefulComponent{counter,sequences,sets,multisets,maps,domains,fvf,snap,paw,heap,mask,wand,functions,predicate,pool,recorders}
  for _,c:=range args{if !sourceMainStatefulKnown(o,l,c){return no,false}}
  if !w.varargs(args){return no,false}
  i:=0;list,k:=sourcewriterlist.FromIteratorQualified(func()(silver.StatefulComponent,bool,bool){if i==len(args){return nil,false,true};v:=args[i];i++;return v,true,true});if !k{return no,false}
  l.retained=list;return list,true
 },func(v sourcewriterlist.List[silver.StatefulComponent])bool{
  same,k:=sourcewriterlist.Same(v,l.retained);return k&&same&&v.Len()==16&&sourcewriterlist.Forall(v,func(c silver.StatefulComponent)bool{return sourceMainStatefulKnown(o,l,c)})
 })
}
func sourceMainVerifierLifecycle(b *DefaultMainVerifierBase,op string)bool{
 if !sourceMainVerifierKnown(b){return false};o:=b.sourceMain;l:=o.lifecycle
 if l==nil||!l.w.known(o.self)||l.main!=o.self{return false}
 // Original super.start/stop before first lazy stateful list demand.
 if !sourceBaseVerifierLifecycle(&b.BaseVerifierBase,op){return false}
 items,k:=sourceMainStatefulComponents(o,l);if !k{return false}
 // Actual immutable List.foreach head, callback then tail.
 for !items.IsEmpty(){
  c:=sourcewriterlist.Head(items);if !sourceMainStatefulKnown(o,l,c){return false}
  switch x:=c.(type){
  case *DefaultVerificationPoolManager:if op=="Start"{if !sourceVerificationPoolStart(x){return false}}else if op=="Stop"{if !sourceVerificationPoolStop(x){return false}}else{return false}
  case *MultiRunRecordersT:if !sourceMultiRunRecordersLifecycle(x,op){return false}
  default:if op=="Start"{c.Start()}else if op=="Stop"{c.Stop()}else{return false}
  }
  items=sourcewriterlist.DropOne(items)
 }
 return true
}
// Bind the original Silicon.verify input-file assignment to the same
// actual source module demanded by Main's stateful list, not a native
// compatibility Option/recorders map.
func sourceSiliconBindMainRecorderSource(w *sourceSiliconVerifyPrefixEffects,m *DefaultMainVerifierImpl)bool{
 if w==nil||w.self!=w||w.recorderSource!=nil||w.silicon==nil||m==nil||w.silicon.verifier!=m||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||m.sourceMain.lifecycle==nil{return false}
 l:=m.sourceMain.lifecycle
 w.recorderSource=func(actual *MultiRunRecordersT,s sourceoption.Option[string])bool{
  receiver,k:=sourceMultiRunRecordersModule(l.w.recorders);return k&&actual==receiver&&sourceMultiRunRecordersSetSource(receiver,s)
 }
 return true
}
