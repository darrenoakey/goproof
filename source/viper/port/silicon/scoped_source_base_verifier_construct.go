// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BaseVerifier constructor and selected actual lifecycle.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceBaseVerifierWitness struct{
 self *sourceBaseVerifierWitness
 class func(string)bool
 listModule func()bool
 counterDefault func()(int32,bool)
 errorAtomic func()(any,bool)
 knownAtomic func(any)bool
 loggerModule,loggerFactoryClass func()bool
 className func(BaseVerifier)(string,bool)
 getLogger func(string)(any,bool)
 wrapLogger func(any)(*logging.Logger,bool)
 mutableMapModule func()bool
 counterKeys *scalachamp.Ops[any]
 maskHeap func(*Config)(bool,bool)
 defaultHeap func()(HeapSupportRules,bool)
 knownHeap func(HeapSupportRules)bool
 modules *sourceAtomicSortModuleWitness
 sanitizer *sourceSanitizerEffects
 domains *sourceDomainsTranslatorEffects
 ids *sourceDefaultIdentifierFactoryWitness
 triggers *sourceTriggerGeneratorEffects
 axiom *sourceAxiomRewriterWitness
 decider func(*DefaultDeciderProviderBase)(*sourceDefaultDeciderWitness,bool)
 deciderStart func(*DefaultDeciderT)(*sourceDeciderStartWitness,bool)
}
func(w *sourceBaseVerifierWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.listModule!=nil&&w.counterDefault!=nil&&w.errorAtomic!=nil&&w.knownAtomic!=nil&&w.loggerModule!=nil&&w.loggerFactoryClass!=nil&&w.className!=nil&&w.getLogger!=nil&&w.wrapLogger!=nil&&w.mutableMapModule!=nil&&w.counterKeys!=nil&&w.maskHeap!=nil&&w.defaultHeap!=nil&&w.knownHeap!=nil&&w.modules!=nil&&w.sanitizer.known()&&w.domains.known()&&w.ids.known()&&w.triggers.known()&&w.axiom.known()&&w.decider!=nil&&w.deciderStart!=nil}
type sourceBaseVerifierOwner struct{
 self BaseVerifier;base *BaseVerifierBase;w *sourceBaseVerifierWitness
 config *Config;uniqueID string
 atomic any;logger *logging.Logger
 symbEx sourceoption.Option[MemberSymbExLogger]
 counters *scalachamp.SourceMutableLookupMap[any,*Counter]
 heap *DefaultHeapSupporterT
 formatter *DefaultStateFormatter
 symbol *DefaultSymbolConverterImpl;sortFactory *sourceSymbolSortFactory
 term *TermToSMTLib2Converter;domain *DefaultDomainsTranslator
 ids *DefaultIdentifierFactory;chunk *DefaultChunkFactory;trigger *TriggerGenerator
 axiom *AxiomRewriter;quantifier *DefaultQuantifierSupporter;snapshot *DefaultSnapshotSupporter
 decider *DefaultDeciderT
 minimal *sourceMinimalConsolidatorOwner
 defaultConsolidator *sourceDefaultConsolidatorOwner
 components sourcewriterlist.List[silver.StatefulComponent]
 ready bool
}
func sourceBaseVerifierConstruct(b *BaseVerifierBase,self BaseVerifier,config *Config,id string,w *sourceBaseVerifierWitness)bool{
 if b==nil||self==nil||!sourceBaseVerifierConcreteSelf(b,self)||b.sourceBase!=nil||b.config!=nil||b.VerifierBase.sourceVerifier!=nil||config==nil||!w.known(){return false}
 o:=&sourceBaseVerifierOwner{self:self,base:b,w:w,config:config,uniqueID:id};b.sourceBase=o
 b.config,b.uniqueId=config,id
 // Original inherited Verifier trait errorsReportedSoFar AtomicInteger(0);
 // DebugHeapRecorder and later state consolidator lazies remain untouched.
 if !w.class("java.util.concurrent.atomic.AtomicInteger"){return false}
 a,k:=w.errorAtomic();if !k||!w.knownAtomic(a){return false};o.atomic=a;b.VerifierBase.thisVerifier=self;b.VerifierBase.sourceVerifier=o
 b.deciderProvider.InitSelf(self);b.deciderProvider.self_=self
 // Logger companion receiver, independent LoggerFactory and interpolated
 // actual runtime class name then retained unique identifier.
 if !w.loggerModule()||!w.loggerFactoryClass(){return false}
 className,k:=w.className(self);if !k{return false}
 raw,k:=w.getLogger(className+"-"+id);if !k||raw==nil{return false}
 o.logger,k=w.wrapLogger(raw);if !k||o.logger==nil{return false};b.logger=o.logger
 o.symbEx=sourceoption.None[MemberSymbExLogger]()
 if !w.mutableMapModule(){return false}
 o.counters,k=scalachamp.NewSourceKnownSizeMutableMap[any,*Counter](w.counterKeys,0);if !k{return false}
 mask,k:=w.maskHeap(config);if !k||mask{return false}
 heap,k:=w.defaultHeap();if !k{return false};o.heap,k=heap.(*DefaultHeapSupporterT);if !k||o.heap!=DefaultHeapSupporter||!w.knownHeap(o.heap){return false};b.heapSupporter=o.heap
 if !w.class("DefaultStateFormatter"){return false};o.formatter=sourceNewDefaultStateFormatter();b.stateFormatter=o.formatter
 if !w.class("DefaultSymbolConverter"){return false};o.symbol,k=sourceNewDefaultSymbolConverter();if !k{return false};b.symbolConverter=o.symbol
 o.sortFactory,k=sourceNewSymbolSortFactory(o.symbol,w.modules);if !k{return false}
 if !w.class("TermToSMTLib2Converter"){return false};o.term,k=sourceNewSMTTermConverter(w.sanitizer);if !k{return false};b.termConverter=o.term
 o.domain,k=sourceNewDomainsTranslator(w.domains);if !k{return false};b.domainTranslator=o.domain
 if !w.class("DefaultIdentifierFactory"){return false};o.ids,k=sourceNewDefaultIdentifierFactory(id,w.ids);if !k{return false};b.identifierFactory=o.ids
 if !w.class("DefaultChunkFactory"){return false};o.chunk=sourceNewDefaultChunkFactory();b.chunkFactory=o.chunk
 o.trigger,k=sourceNewTriggerGenerator(w.triggers);if !k{return false};b.triggerGenerator=o.trigger
 // Original AxiomRewriter class demand before its Counter argument
 // and then retained TriggerGenerator argument.
 if !w.class("AxiomRewriter")||!w.class("Counter"){return false};first,k:=w.counterDefault();if !k||first!=0{return false};counter:=sourceNewCounter(first)
 generator:=self.TriggerGenerator();if generator!=o.trigger{return false};o.axiom,k=sourceNewAxiomRewriter(counter,generator,w.axiom);if !k{return false};b.axiomRewriter=o.axiom
 if !w.class("DefaultQuantifierSupporter"){return false};generator=self.TriggerGenerator();if generator!=o.trigger{return false};o.quantifier,k=sourceNewDefaultQuantifierSupporter(generator);if !k{return false};b.quantifierSupporter=o.quantifier
 // Independent original Config.maskHeapMode; non-mask selected.
 mask,k=w.maskHeap(config);if !k||mask{return false}
 if !w.class("DefaultSnapshotSupporter"){return false};symbol,known:=self.SymbolConverter().(*DefaultSymbolConverterImpl);if !known||symbol!=o.symbol{return false};o.snapshot,k=sourceNewDefaultSnapshotSupporter(symbol,o.sortFactory,w.modules);if !k{return false};b.snapshotSupporter=o.snapshot
 // Original statefulSubcomponents List eager decider getter before
 // termConverter and identifierFactory. Binding itself is technical.
 dw,k:=w.decider(&b.deciderProvider);if !k||dw==nil||dw.self!=dw||dw.provider!=&b.deciderProvider{return false}
 // Actual enclosing BaseVerifier stable source fields; provider identity
 // and actual reporter/lifecycle witnesses remain required.
 dw.ownerKnown=func(p DefaultDeciderProvider)bool{return p==self&&sourceBaseVerifierConstructionFieldsKnown(b)}
 dw.uniqueId=func(p DefaultDeciderProvider)(string,bool){if p!=self||!sourceBaseVerifierConstructionFieldsKnown(b){return "",false};return b.UniqueId(),true}
 dw.converter=func(p DefaultDeciderProvider)(*TermToSMTLib2Converter,bool){if p!=self||!sourceBaseVerifierConstructionFieldsKnown(b){return nil,false};return b.TermConverter(),true}
 dw.ids=func(p DefaultDeciderProvider)(*DefaultIdentifierFactory,bool){if p!=self||!sourceBaseVerifierConstructionFieldsKnown(b){return nil,false};actual,k:=b.IdentifierFactory().(*DefaultIdentifierFactory);return actual,k&&actual==o.ids}
 if !sourceDefaultDeciderBind(&b.deciderProvider,dw){return false}
 if !w.listModule(){return false}
 actual:=self.Decider();o.decider,k=actual.(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(o.decider){return false}
 sw,k:=w.deciderStart(o.decider);if !k||!sourceDefaultDeciderBindStart(o.decider,sw){return false}
 // Complete independent constructor arguments before the logical
 // positive varargs List.from cons builder. Physical wrapper held.
 term:=self.(interface{TermConverter()*TermToSMTLib2Converter}).TermConverter();ids,known:=self.IdentifierFactory().(*DefaultIdentifierFactory);if !known||term!=o.term||ids!=o.ids{return false}
 args:=[3]silver.StatefulComponent{o.decider,term,ids};i:=0
 o.components,k=sourcewriterlist.FromIteratorQualified(func()(silver.StatefulComponent,bool,bool){if i==len(args){return nil,false,true};v:=args[i];i++;return v,true,true});if !k{return false}
 o.ready=true
 return sourceBaseVerifierKnown(b)
}
func sourceBaseVerifierConcreteSelf(b *BaseVerifierBase,self BaseVerifier)bool{
 if b==nil||b.Self()!=self{return false}
 switch actual:=self.(type){
 case *DefaultMainVerifierImpl:return actual!=nil&&&actual.DefaultMainVerifierBase.BaseVerifierBase==b
 case *WorkerVerifierImpl:return actual!=nil&&&actual.WorkerVerifierBase.BaseVerifierBase==b
 }
 return false
}
func(b *BaseVerifierBase)requireSourceBaseConstructionGetter(name string){
 if b.sourceBase==nil{return};o:=b.sourceBase
 if o.base==b&&sourceBaseVerifierConcreteSelf(b,o.self)&&o.w.known(){
  switch name{case "SymbolConverter":if o.symbol==b.symbolConverter&&o.sortFactory.known(o.symbol){return};case "TriggerGenerator":if o.trigger==b.triggerGenerator&&sourceTriggerGeneratorKnown(o.trigger){return}}
 }
 panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected BaseVerifier source construction getter held"})
}
func sourceBaseVerifierConstructionFieldsKnown(b *BaseVerifierBase)bool{
 if b==nil||b.sourceBase==nil{return false};o:=b.sourceBase
 return o.base==b&&sourceBaseVerifierConcreteSelf(b,o.self)&&o.w.known()&&o.config==b.config&&o.uniqueID==b.uniqueId&&b.VerifierBase.sourceVerifier==o&&b.VerifierBase.thisVerifier==o.self&&o.w.knownAtomic(o.atomic)&&o.logger!=nil&&o.logger==b.logger&&o.symbEx.Known()&&o.counters!=nil&&o.w.knownHeap(o.heap)&&o.heap==b.heapSupporter&&sourceDefaultStateFormatterKnown(o.formatter)&&o.formatter==b.stateFormatter&&o.symbol==b.symbolConverter&&o.sortFactory.known(o.symbol)&&sourceSMTTermConverterKnown(o.term)&&o.term==b.termConverter&&sourceDomainsTranslatorKnown(o.domain)&&o.domain==b.domainTranslator&&sourceDefaultIdentifierFactoryKnown(o.ids)&&o.ids==b.identifierFactory&&sourceDefaultChunkFactoryKnown(o.chunk)&&o.chunk==b.chunkFactory&&sourceTriggerGeneratorKnown(o.trigger)&&o.trigger==b.triggerGenerator&&sourceAxiomRewriterKnown(o.axiom)&&o.axiom==b.axiomRewriter&&sourceDefaultQuantifierSupporterKnown(o.quantifier)&&o.quantifier==b.quantifierSupporter&&o.snapshot!=nil&&o.snapshot==b.snapshotSupporter&&o.snapshot.sourceSnapshot.known(o.snapshot)
}
func sourceBaseVerifierKnown(b *BaseVerifierBase)bool{
 if !sourceBaseVerifierConstructionFieldsKnown(b){return false};o:=b.sourceBase
 return o.ready&&o.decider!=nil&&sourceDefaultDeciderKnown(o.decider)&&o.components.Known()
}
func(b *BaseVerifierBase)requireSourceBaseIfMarked(){if b.sourceBase!=nil&&!sourceBaseVerifierConstructionFieldsKnown(b){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected BaseVerifier owner held"})}}
func(b *BaseVerifierBase)requireOrdinarySourceBase(){if b.sourceBase!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected BaseVerifier native entry held"})}}
func sourceBaseVerifierLifecycle(b *BaseVerifierBase,op string)bool{
 if !sourceBaseVerifierKnown(b){return false};o:=b.sourceBase
 if op=="Start"{b.NoOpStatefulComponentBase.Start()}else if op=="Stop"{b.NoOpStatefulComponentBase.Stop()}else{return false}
 these:=o.components
 for !these.IsEmpty(){component:=sourcewriterlist.Head(these)
  switch x:=component.(type){
  case *DefaultDeciderT:if x!=o.decider{return false};if op=="Start"{if !sourceDefaultDeciderStart(x){return false}}else if !sourceDefaultDeciderStop(x){return false}
  case *TermToSMTLib2Converter:if x!=o.term{return false};if op=="Start"{if !sourceSMTConverterStart(x){return false}}else if !sourceSMTConverterStop(x){return false}
  case *DefaultIdentifierFactory:if x!=o.ids||!sourceDefaultIdentifierFactoryKnown(x){return false};if op=="Start"{x.Start()}else{x.Stop()}
  default:return false
  }
  these=sourcewriterlist.DropOne(these)
 }
 return true
}
