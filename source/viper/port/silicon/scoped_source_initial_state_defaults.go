// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original State.apply named member arguments and independently
// generated default accessors, selected debug=false source path.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceInitialStateArgs struct{
 program *silver.Program;member sourceoption.Option[silver.Member];currentBlock sourceoption.Option[any]
 predicateData,functionData scala21318treeseqmap.SourceValueTreeSeqMap
 qpFields *sourceBuiltinOrderedSet[*silver.Field];qpPredicates *sourceBuiltinOrderedSet[*silver.Predicate];qpWands *sourceBuiltinOrderedSet[*MagicWandIdentifier]
 permLocations *sourceBuiltinOrderedSet[silver.Location]
 predicateSnapMap,predicateFormalMap scala21318treeseqmap.SourceValueTreeSeqMap
 resourceTriggers *sourceBuiltinOrderedSet[any]
 mce,mceQP bool;moreJoins *rt.EnumValue
}
type sourceStateDefaultWitness struct{
 self *sourceStateDefaultWitness
 access func()(first,known bool)
 mapModule func()(any,bool)
 defaultDemand func(*StateObjT,int)bool
 class func()bool
 storeHeap *sourceStateEmptyOwnersWitness
 empty *sourceRecorderHandlerEmptyWitness
 arps *sourceBuiltinOrderedWitness[*Var]
 stackEmpty,stackLiteral func()bool
 possibleKeys *scalachamp.Ops[silver.Exp]
 mapLiteralModule,mapLiteralVarargs func()bool
 mapLiteralIterator func()(bool,bool)
 recorder *sourceNoopRecorderWitness
 permission *sourcePermissionLiteralWitness
 cache *sourceSnapshotCacheEmptyWitness
 verifierConfig func()(*Config,bool)
 debug,respect func(*Config)(bool,bool)
 joinKnown func(*rt.EnumValue)bool
}
func(w *sourceStateDefaultWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.mapModule!=nil&&w.defaultDemand!=nil&&w.class!=nil&&w.storeHeap.known()&&w.empty.known()&&w.arps.known()&&w.stackEmpty!=nil&&w.stackLiteral!=nil&&w.possibleKeys!=nil&&w.mapLiteralModule!=nil&&w.mapLiteralVarargs!=nil&&w.mapLiteralIterator!=nil&&w.recorder.known()&&w.permission.known()&&w.cache.known()&&w.verifierConfig!=nil&&w.debug!=nil&&w.respect!=nil&&w.joinKnown!=nil}
type sourceStateModuleOwner struct{self *StateObjT;w *sourceStateDefaultWitness;oldHeapsModule any}
type sourceStateApplyToken struct{self *sourceStateApplyToken;owner *sourceStateModuleOwner;used bool}
func sourceStateApplyDemand(w *sourceStateDefaultWitness)(*sourceStateApplyToken,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false};o:=StateObj
 if first{
  if o.sourceState!=nil||o.sourceNativeState{return nil,false}
  // Original State companion eager val OldHeaps = Map retains
  // actual package TreeSeqMap companion, not an empty Map instance.
  m,k:=w.mapModule();if !k||m==nil{return nil,false};o.sourceState=&sourceStateModuleOwner{self:o,w:w,oldHeapsModule:m}
 }
 if o.sourceState==nil||o.sourceState.self!=o||o.sourceState.w!=w||o.sourceNativeState{return nil,false}
 t:=&sourceStateApplyToken{owner:o.sourceState};t.self=t;return t,true
}
type sourceStateQuantifiedPair struct{v *Var;exp sourceoption.Option[silver.AbstractLocalVar]}
type sourceInitialStateOwner struct{
 self *State;w *sourceStateDefaultWitness;args sourceInitialStateArgs
 store *MapBackedStore;heap *ListBackedHeap
 oldHeaps,debugOldHeaps,ssCache,pmCache any
 currentBlock sourceoption.Option[any];temporaryHeapRecord sourceoption.Option[any]
 parallelize,recordVisited,retrying,underJoin,conserving,recordPossible,triggerExp,isEvalInOld,exhaleExt,isInPackage,assertReadOnly,smDomainNeeded bool
 visited sourcewriterlist.List[*silver.Predicate]
 methodCfg *silver.SilverCfg
 invariantContexts,reserveHeaps sourcewriterlist.List[Heap]
 arps *sourceBuiltinOrderedSet[*Var]
 quantified,packaging sourcewriterlist.List[*sourceStateQuantifiedPair]
 recorder *NoopFunctionRecorderT
 functionRecorder *ActualFunctionRecorder
 specification *sourceSpecificationStateOwner
 predicateVerification *sourcePredicateStateOwner
 queuedMethod *sourceMethodQueuedStateOwner
 methodVerify *sourceMethodVerifyStateOwner
 methodNested *sourceMethodNestedStateOwner
 possible scala21318treeseqmap.SourceTypedTreeSeqMap[silver.Exp,Term]
 partiallyConsumed sourceoption.Option[Heap]
 scaling PermLiteral;scalingExp sourceoption.Option[silver.Exp]
 reserveCfgs sourcewriterlist.List[*silver.SilverCfg]
 cache *SnapshotMapCache
 qpTag sourceoption.Option[int32];retryLevel int32
 methodVerification,mayUpper,lastRetry,recordingHeaps bool
}
func sourceStateArgsKnown(a sourceInitialStateArgs,w *sourceStateDefaultWitness)bool{
 if _,k:=silver.ScopedSourceProgramFieldsOf(a.program);!k||!a.member.Known()||a.member.IsEmpty()||!a.currentBlock.Known()||!a.currentBlock.IsEmpty()||!a.predicateData.Known()||!a.functionData.Known()||!a.qpFields.known()||!a.qpPredicates.known()||!a.qpWands.known()||!a.permLocations.known()||!a.predicateSnapMap.Known()||!a.predicateFormalMap.Known()||!a.resourceTriggers.known()||!w.joinKnown(a.moreJoins){return false}
 return silver.ScopedSourceSiliconInitialStateMemberKnown(a.member.Get())
}
func sourceInitialStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false};o:=s.sourceInitialState
 return o.functionRecorder==nil&&o.predicateVerification==nil&&o.queuedMethod==nil&&o.methodVerify==nil&&o.methodNested==nil&&sourceMemberStateFieldsKnown(s,o)&&sourceNoopRecorderKnown(o.recorder)
}
func sourceMemberStateFieldsKnown(s *State,o *sourceInitialStateOwner)bool{
 return o!=nil&&o.self==s&&o.w.known()&&sourceStateArgsKnown(o.args,o.w)&&sourceStateStoreKnown(o.store)&&sourceStateHeapKnown(o.heap)&&sourcePermissionLiteralKnown(o.scaling)&&sourceSnapshotCacheKnown(o.cache)&&o.possible.Known()&&o.currentBlock.Known()&&o.temporaryHeapRecord.Known()&&o.visited.Known()&&o.invariantContexts.Known()&&o.reserveHeaps.Known()&&o.arps.known()&&o.quantified.Known()&&o.packaging.Known()&&o.partiallyConsumed.Known()&&o.scalingExp.Known()&&o.reserveCfgs.Known()&&o.qpTag.Known()
}
func(s *State)requireOrdinaryInitialState(){if s!=nil&&s.sourceInitialState!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source State native field/operation held"})}}
func sourceStateApplyMember(t *sourceStateApplyToken,a sourceInitialStateArgs)(*State,bool){
 if t==nil||t.self!=t||t.used||t.owner==nil||t.owner!=StateObj.sourceState||!t.owner.w.known(){return nil,false};t.used=true;w:=t.owner.w
 if !sourceStateArgsKnown(a,w){return nil,false}
 // Named arguments have already been evaluated by caller in source
 // occurrence order. Only omitted generated defaults now evaluated
 // in original primary parameter ordinal order, same captured module.
 o:=&sourceInitialStateOwner{w:w,args:a,currentBlock:a.currentBlock}
 d:=func(i int)bool{return w.defaultDemand(t.owner.self,i)}
 var k bool
 if !d(1){return nil,false};o.store,k=sourceStateStoreEmpty(w.storeHeap);if !k{return nil,false}
 if !d(2){return nil,false};o.heap,k=sourceStateHeapEmpty(w.storeHeap);if !k{return nil,false}
 if !d(8){return nil,false};o.oldHeaps,k=w.empty.mapEmpty();if !k||o.oldHeaps==nil{return nil,false}
 if !d(9){return nil,false};o.debugOldHeaps,k=w.empty.mapEmpty();if !k||o.debugOldHeaps==nil{return nil,false}
 if !d(10){return nil,false};o.temporaryHeapRecord=sourceoption.None[any]()
 if !d(11){return nil,false};o.parallelize=false
 if !d(12){return nil,false};o.recordVisited=false
 if !d(13){return nil,false};o.visited=sourcewriterlist.Nil[*silver.Predicate]()
 if !d(14){return nil,false};o.methodCfg=nil
 if !d(15)||!w.stackEmpty(){return nil,false};o.invariantContexts=sourcewriterlist.Nil[Heap]()
 if !d(16){return nil,false};o.arps,k=sourceBuiltinOrderedEmpty(w.arps);if !k{return nil,false}
 if !d(17){return nil,false};o.quantified=sourcewriterlist.Nil[*sourceStateQuantifiedPair]()
 if !d(18){return nil,false};o.packaging=sourcewriterlist.Nil[*sourceStateQuantifiedPair]()
 if !d(19){return nil,false};o.retrying=false
 if !d(20){return nil,false};o.underJoin=false
 if !d(21){return nil,false};o.recorder,k=sourceNoopFunctionRecorder(w.recorder);if !k{return nil,false}
 if !d(22){return nil,false};o.conserving=false
 if !d(23){return nil,false};o.recordPossible=false
 if !d(24){return nil,false};o.possible,k=scala21318treeseqmap.NewSourceTypedTreeSeqEmptyLiteral[silver.Exp,Term](w.possibleKeys,w.mapLiteralModule,w.mapLiteralVarargs,w.mapLiteralIterator);if !k{return nil,false}
 if !d(25){return nil,false};o.triggerExp=false
 if !d(26){return nil,false};o.partiallyConsumed=sourceoption.None[Heap]()
 if !d(27){return nil,false};o.scaling,k=sourcePermissionLiteral(w.permission,true);if !k{return nil,false}
 if !d(28){return nil,false}
 c,k:=w.verifierConfig();if !k||c==nil{return nil,false};debug,k:=w.debug(c);if !k||debug{return nil,false};o.scalingExp=sourceoption.None[silver.Exp]()
 if !d(29){return nil,false};o.isEvalInOld=false
 if !d(30){return nil,false};o.reserveHeaps=sourcewriterlist.Nil[Heap]()
 if !d(31)||!w.stackLiteral(){return nil,false};o.reserveCfgs=sourcewriterlist.Nil[*silver.SilverCfg]()
 if !d(32){return nil,false};o.exhaleExt=false
 if !d(33){return nil,false};o.isInPackage=false
 if !d(34){return nil,false};o.ssCache,k=w.empty.mapEmpty();if !k||o.ssCache==nil{return nil,false}
 if !d(35){return nil,false};o.assertReadOnly=false
 if !d(40){return nil,false};o.cache,k=sourceSnapshotMapCacheEmpty(w.cache);if !k{return nil,false}
 if !d(41){return nil,false};o.pmCache,k=w.empty.mapEmpty();if !k||o.pmCache==nil{return nil,false}
 if !d(42){return nil,false};o.smDomainNeeded=false
 if !d(43){return nil,false};o.qpTag=sourceoption.None[int32]()
 if !d(46){return nil,false};o.retryLevel=0
 // Actual same erased Map.empty identity across independent fields.
 for _,value:=range []any{o.debugOldHeaps,o.ssCache,o.pmCache}{same,k:=w.empty.same(o.oldHeaps,value);if !k||!same{return nil,false}}
 // Original generated apply invokes fresh State class after all
 // source parameters. Constructor body derived vals in original order.
 if !w.class(){return nil,false};s:=&State{};o.self=s
 if a.member.IsEmpty(){o.methodVerification=true}else{_,o.methodVerification=a.member.Get().(*silver.Method)}
 if a.member.IsEmpty(){o.mayUpper=true}else{_,fn:=a.member.Get().(*silver.Function);if !fn{o.mayUpper=true}else{c,k:=w.verifierConfig();if !k||c==nil{return nil,false};o.mayUpper,k=w.respect(c);if !k{return nil,false}}}
 o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 s.sourceInitialState=o;return s,sourceInitialStateKnown(s)
}
