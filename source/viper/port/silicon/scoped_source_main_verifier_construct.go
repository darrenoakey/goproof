// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected DefaultMainVerifier constructor and eager preamble orders.
package silicon
import "gobra-direct/viper/silver"
type sourceMainVerifierNewEffects struct{
 self *sourceMainVerifierNewEffects
 class func(string)bool
 base *sourceBaseVerifierWitness
 setConfig func(*Config)bool
 debug func(*Config)(bool,bool)
 reporterKnown func(silver.Reporter)bool
 reporterSame func(silver.Reporter,silver.Reporter)(bool,bool)
 rootKnown func(SymbExLogger[MemberSymbExLogger])bool
 rootSame func(SymbExLogger[MemberSymbExLogger],SymbExLogger[MemberSymbExLogger])(bool,bool)
 reader *sourcePreambleStreamEffects
 builtin *sourceBuiltinNewEffects
 user func(*sourceSymbolSortFactory)(*sourceUserDomainNewEffects,bool)
 qp *sourceQPPreambleWitness
 snapMaps *sourcePredicateSnapMapWitness
 wandSet *sourceInsertionOrderedSortModuleWitness
 special *sourceSpecialSortModuleWitness
 factories *sourceSelectedFactoryWitness
 functions func(DefaultMainVerifier)(*sourceFunctionsSupporterWitness,bool)
 predicate func(DefaultMainVerifier)(*sourcePredicateSupporterWitness,bool)
 predicateModule func(DefaultMainVerifier)(first,known bool)
 seqModule func()bool
 varargs func([]any)bool
}
func(w *sourceMainVerifierNewEffects)known()bool{
 return w!=nil&&w.self==w&&w.class!=nil&&w.base.known()&&w.setConfig!=nil&&w.debug!=nil&&w.reporterKnown!=nil&&w.reporterSame!=nil&&w.rootKnown!=nil&&w.rootSame!=nil&&w.reader!=nil&&w.builtin.known()&&w.user!=nil&&w.qp.known()&&w.snapMaps.known()&&w.wandSet!=nil&&w.special!=nil&&w.factories.known()&&w.functions!=nil&&w.predicate!=nil&&w.predicateModule!=nil&&w.seqModule!=nil&&w.varargs!=nil
}
type sourceMainVerifierNewToken struct{self *sourceMainVerifierNewToken;w *sourceMainVerifierNewEffects;used bool}
func sourceMainVerifierNewDemand(w *sourceMainVerifierNewEffects)(*sourceMainVerifierNewToken,bool){
 if !w.known()||!w.class("DefaultMainVerifier"){return nil,false}
 t:=&sourceMainVerifierNewToken{w:w};t.self=t;return t,true
}
type sourceMainVerifierOwner struct{
 verificationStarted bool
 self *DefaultMainVerifierImpl;base *DefaultMainVerifierBase;w *sourceMainVerifierNewEffects
 config *Config;reporter silver.Reporter;root SymbExLogger[MemberSymbExLogger];debug bool
 counter *Counter;reader *SMTLib2PreambleReader
 sequences *DefaultSequencesContributor;sets *DefaultSetsContributor;multisets *DefaultMultisetsContributor;maps *DefaultMapsContributor;domains *DefaultDomainsContributor
 fvf *DefaultFieldValueFunctionsContributor;snap *PredicateSnapGenerator;heap *MaskHeapFunctionsContributor;paw *DefaultPredicateAndWandSnapFunctionsContributor;wand *MagicWandSnapFunctionsContributor
 functionWitness *sourceFunctionsSupporterWitness;functions *DefaultFunctionsSupporterT
 predicateWitness *sourcePredicateSupporterWitness;predicate *PredicateSupporterObjT
 orders *sourceMainPreambleOrders
 workers *sourceMainWorkerWitness
 poolNew *sourceVerificationPoolNewEffects
 lifecycle *sourceMainLifecycleOwner
 aggregate *sourceMainAggregateWitness
 preamble *sourceMainCompletePreambleEffects
 ready bool
}
func sourceMainVerifierConstruct(t *sourceMainVerifierNewToken,config *Config,reporter silver.Reporter,root SymbExLogger[MemberSymbExLogger])(*DefaultMainVerifierImpl,bool){
 if t==nil||t.self!=t||t.used||!t.w.known()||config==nil||!t.w.reporterKnown(reporter)||!t.w.rootKnown(root){return nil,false};t.used=true;w:=t.w
 x:=&DefaultMainVerifierImpl{};x.InitSelf(x);b:=&x.DefaultMainVerifierBase
 o:=&sourceMainVerifierOwner{self:x,base:b,w:w,config:config,reporter:reporter,root:root};b.sourceMain=o;b.reporter=reporter;b.rootSymbExLogger=root
 if !sourceBaseVerifierConstruct(&b.BaseVerifierBase,x,config,"00",w.base){return nil,false}
 if !w.setConfig(config){return nil,false}
 debug,k:=w.debug(config);if !k||debug{return nil,false};o.debug=debug;b.debugMode=debug
 if !w.class("Counter"){return nil,false};o.counter=sourceNewCounter(1);b.uniqueIdCounter=o.counter
 if !w.class("SMTLib2PreambleReader"){return nil,false};o.reader,k=sourceNewSMTLib2PreambleReader(w.reader);if !k{return nil,false};b.preambleReader=o.reader
 // Original four independent new expressions, class demand before
 // actual retained domainTranslator getter and config argument.
 for _,kind:=range []string{"Seq","Set","Multiset","Map"}{
  token,k:=sourceBuiltinNewDemand(w.builtin,kind);if !k{return nil,false}
  d:=x.DomainTranslator();if d!=b.sourceBase.domain{return nil,false}
  actual,k:=sourceBuiltinConstruct(token,d,config);if !k{return nil,false}
  switch kind{
  case "Seq":o.sequences,k=actual.(*DefaultSequencesContributor);if !k{return nil,false};b.sequencesContributor=o.sequences
  case "Set":o.sets,k=actual.(*DefaultSetsContributor);if !k{return nil,false};b.setsContributor=o.sets
  case "Multiset":o.multisets,k=actual.(*DefaultMultisetsContributor);if !k{return nil,false};b.multisetsContributor=o.multisets
  case "Map":o.maps,k=actual.(*DefaultMapsContributor);if !k{return nil,false};b.mapsContributor=o.maps
  }
 }
 user,k:=w.user(b.sourceBase.sortFactory);if !k||user==nil||user.sortFactory!=b.sourceBase.sortFactory{return nil,false}
 ut,k:=sourceUserDomainNewDemand(user);if !k{return nil,false}
 symbol,k:=x.SymbolConverter().(*DefaultSymbolConverterImpl);if !k{return nil,false};domain:=x.DomainTranslator()
 o.domains,k=sourceUserDomainConstruct(ut,symbol,domain);if !k{return nil,false};b.domainsContributor=o.domains
 if !w.class("DefaultFieldValueFunctionsContributor"){return nil,false}
 r,k:=x.PreambleReader().(*SMTLib2PreambleReader);if !k{return nil,false};symbol,k=x.SymbolConverter().(*DefaultSymbolConverterImpl);if !k{return nil,false};term:=x.TermConverter()
 o.fvf,k=sourceNewFieldValueFunctionsContributor(r,symbol,term,config,w.qp);if !k{return nil,false};b.fieldValueFunctionsContributor=o.fvf
 if !w.class("PredicateSnapGenerator"){return nil,false};symbolRaw:=x.SymbolConverter();supporter:=x.SnapshotSupporter()
 o.snap,k=sourceNewPredicateSnapGenerator(symbolRaw,supporter,w.snapMaps);if !k{return nil,false};b.predSnapGenerator=o.snap
 if !w.class("MaskHeapFunctionsContributor"){return nil,false}
 r,k=x.PreambleReader().(*SMTLib2PreambleReader);if !k{return nil,false};symbol,k=x.SymbolConverter().(*DefaultSymbolConverterImpl);if !k{return nil,false};term=x.TermConverter()
 o.heap,k=sourceNewMaskHeapFunctionsContributor(r,symbol,term,config,w.qp);if !k{return nil,false};b.heapFunctionsContributor=o.heap
 if !w.class("DefaultPredicateAndWandSnapFunctionsContributor"){return nil,false};r,k=x.PreambleReader().(*SMTLib2PreambleReader);if !k{return nil,false};term=x.TermConverter();snap:=x.PredSnapGenerator()
 o.paw,k=sourceNewPredicateAndWandSnapFunctionsContributor(r,term,snap,config,w.qp);if !k{return nil,false};b.predicateAndWandSnapFunctionsContributor=o.paw
 if !w.class("MagicWandSnapFunctionsContributor"){return nil,false};r,k=x.PreambleReader().(*SMTLib2PreambleReader);if !k{return nil,false}
 o.wand,k=sourceNewMagicWandPreambleContributor(r,w.wandSet,w.special,w.factories);if !k{return nil,false};b.magicWandSnapFunctionsContributor=o.wand
 // Original verificationPoolManager and statefulSubcomponents Lazies
 // untouched, nested modules remain unforced until actual eager order.
 ow:=&sourceMainPreambleOrderWitness{verifier:x,component:func(v DefaultMainVerifier,name string)(any,bool){if v!=x{return nil,false};return sourceMainPreambleActualGetter(x,name)},knownComponent:func(a any)bool{return sourceMainPreambleComponentKnown(o,a)},seqModule:w.seqModule,varargs:w.varargs};ow.self=ow
 o.orders,k=sourceMainNewPreambleOrders(x,ow);if !k{return nil,false};o.ready=true
 return x,sourceMainVerifierKnown(b)
}
func sourceMainPrimaryKnown(b *DefaultMainVerifierBase)bool{
 if b==nil||b.sourceMain==nil{return false};o:=b.sourceMain
 if o.base!=b||o.self==nil||&o.self.DefaultMainVerifierBase!=b||b.Self()!=o.self||!o.w.known()||!o.w.reporterKnown(o.reporter)||!o.w.rootKnown(o.root){return false}
 same,k:=o.w.reporterSame(o.reporter,b.reporter);if !k||!same{return false};same,k=o.w.rootSame(o.root,b.rootSymbExLogger);return k&&same
}
func sourceMainFunctionsSupporter(b *DefaultMainVerifierBase)(*DefaultFunctionsSupporterT,bool){
 if !sourceMainPrimaryKnown(b)||!sourceBaseVerifierKnown(&b.BaseVerifierBase){return nil,false};o:=b.sourceMain
 if o.functionWitness==nil{
  w,k:=o.w.functions(o.self);if !k||w==nil||w.self!=w||w.verifier!=o.self||w.retained!=nil{return nil,false}
  // Actual original verifier component getters bound to retained concrete self.
  w.converter=func(v Verifier)(*DefaultSymbolConverterImpl,bool){if v!=o.self{return nil,false};x,k:=v.SymbolConverter().(*DefaultSymbolConverterImpl);return x,k&&x==b.sourceBase.symbol}
  w.reporter=func(v Verifier)(silver.Reporter,bool){if v!=o.self{return nil,false};return v.Reporter(),true}
  w.decider=func(v Verifier)(Decider,bool){if v!=o.self{return nil,false};return v.Decider(),true}
  o.functionWitness=w
 }
 x,k:=sourceFunctionsSupporterModule(o.self,o.functionWitness);if !k{return nil,false}
 if o.functions!=nil&&o.functions!=x{return nil,false};o.functions=x;return x,true
}
func sourceMainPredicateSupporter(b *DefaultMainVerifierBase)(*PredicateSupporterObjT,bool){
 if !sourceMainPrimaryKnown(b)||!sourceBaseVerifierKnown(&b.BaseVerifierBase){return nil,false};o:=b.sourceMain
 first,k:=o.w.predicateModule(o.self);if !k{return nil,false}
 if first{
  if o.predicate!=nil||o.predicateWitness!=nil{return nil,false}
  w,k:=o.w.predicate(o.self);if !k||w==nil||w.self!=w||w.verifier!=o.self{return nil,false}
  w.converter=func(v Verifier)(*DefaultSymbolConverterImpl,*sourceSymbolSortFactory,bool){if v!=o.self{return nil,nil,false};c,k:=v.SymbolConverter().(*DefaultSymbolConverterImpl);return c,b.sourceBase.sortFactory,k&&c==b.sourceBase.symbol}
  x,k:=sourceNewPredicateSupporter(o.self,w);if !k{return nil,false};o.predicateWitness=w;o.predicate=x
 }
 return o.predicate,sourcePredicateSupporterKnown(o.predicate)&&o.predicateWitness==o.predicate.sourcePredicateSupporter.witness
}
func sourceMainPreambleActualGetter(x *DefaultMainVerifierImpl,name string)(any,bool){
 switch name{
 case "sequencesContributor":return x.SequencesContributor(),true
 case "setsContributor":return x.SetsContributor(),true
 case "multisetsContributor":return x.MultisetsContributor(),true
 case "mapsContributor":return x.MapsContributor(),true
 case "domainsContributor":return x.DomainsContributor(),true
 case "fieldValueFunctionsContributor":return x.FieldValueFunctionsContributor(),true
 case "heapFunctionsContributor":return x.HeapFunctionsContributor(),true
 case "predicateAndWandSnapFunctionsContributor":return x.PredicateAndWandSnapFunctionsContributor(),true
 case "magicWandSnapFunctionsContributor":return x.MagicWandSnapFunctionsContributor(),true
 case "functionsSupporter":return x.FunctionsSupporter(),true
 case "predicateSupporter":return x.PredicateSupporter(),true
 }
 return nil,false
}
func sourceMainPreambleComponentKnown(o *sourceMainVerifierOwner,a any)bool{
 if o==nil{return false}
 switch x:=a.(type){
 case *DefaultSequencesContributor:return x!=nil&&x==o.sequences&&sourceBuiltinConcreteKnown(x)
 case *DefaultSetsContributor:return x!=nil&&x==o.sets&&sourceBuiltinConcreteKnown(x)
 case *DefaultMultisetsContributor:return x!=nil&&x==o.multisets&&sourceBuiltinConcreteKnown(x)
 case *DefaultMapsContributor:return x!=nil&&x==o.maps&&sourceBuiltinConcreteKnown(x)
 case *DefaultDomainsContributor:return x!=nil&&x==o.domains&&sourceUserDomainKnown(x)
 case *DefaultFieldValueFunctionsContributor:return x!=nil&&x==o.fvf&&sourceQPPreambleKnown(x,x.sourceQP)
 case *MaskHeapFunctionsContributor:return x!=nil&&x==o.heap&&sourceQPPreambleKnown(x,x.sourceQP)
 case *DefaultPredicateAndWandSnapFunctionsContributor:return x!=nil&&x==o.paw&&sourceQPPreambleKnown(x,x.sourceQP)
 case *MagicWandSnapFunctionsContributor:return x!=nil&&x==o.wand&&sourceMagicWandPreambleKnown(x)
 case *DefaultFunctionsSupporterT:return x!=nil&&x==o.functions&&sourceFunctionsSupporterKnown(x)
 case *PredicateSupporterObjT:return x!=nil&&x==o.predicate&&sourcePredicateSupporterKnown(x)
 }
 return false
}
func(b *DefaultMainVerifierBase)requireSourceMainGetter(name string){
 if b.sourceMain==nil{return};o:=b.sourceMain
 if sourceMainPrimaryKnown(b){
  switch name{
  case "Reporter","RootSymbExLogger":return
  case "DebugMode":if b.debugMode==o.debug{return}
  case "PreambleReader":if o.reader!=nil&&b.preambleReader==o.reader&&o.reader.sourcePreamble.known(o.reader){return}
  case "PredSnapGenerator":if b.predSnapGenerator==o.snap{if _,k:=sourcePredicateSnapFields(o.snap);k{return}}
  case "SequencesContributor":if b.sequencesContributor==o.sequences&&sourceMainPreambleComponentKnown(o,o.sequences){return}
  case "SetsContributor":if b.setsContributor==o.sets&&sourceMainPreambleComponentKnown(o,o.sets){return}
  case "MultisetsContributor":if b.multisetsContributor==o.multisets&&sourceMainPreambleComponentKnown(o,o.multisets){return}
  case "MapsContributor":if b.mapsContributor==o.maps&&sourceMainPreambleComponentKnown(o,o.maps){return}
  case "DomainsContributor":if b.domainsContributor==o.domains&&sourceMainPreambleComponentKnown(o,o.domains){return}
  case "FieldValueFunctionsContributor":if b.fieldValueFunctionsContributor==o.fvf&&sourceMainPreambleComponentKnown(o,o.fvf){return}
  case "HeapFunctionsContributor":if b.heapFunctionsContributor==o.heap&&sourceMainPreambleComponentKnown(o,o.heap){return}
  case "PredicateAndWandSnapFunctionsContributor":if b.predicateAndWandSnapFunctionsContributor==o.paw&&sourceMainPreambleComponentKnown(o,o.paw){return}
  case "MagicWandSnapFunctionsContributor":if b.magicWandSnapFunctionsContributor==o.wand&&sourceMainPreambleComponentKnown(o,o.wand){return}
  }
 }
 panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier source getter held"})
}
func sourceMainVerifierKnown(b *DefaultMainVerifierBase)bool{
 if !sourceMainPrimaryKnown(b){return false};o:=b.sourceMain
 return o.ready&&sourceBaseVerifierKnown(&b.BaseVerifierBase)&&sourceCounterKnown(o.counter)&&o.counter==b.uniqueIdCounter&&o.config==b.config&&o.debug==b.debugMode&&o.reader!=nil&&b.preambleReader==o.reader&&o.reader.sourcePreamble.known(o.reader)&&sourceMainPreambleOrdersKnown(o.orders,o.self)&&o.snap!=nil&&b.predSnapGenerator==o.snap&&b.sequencesContributor==o.sequences&&b.setsContributor==o.sets&&b.multisetsContributor==o.multisets&&b.mapsContributor==o.maps&&b.domainsContributor==o.domains&&b.fieldValueFunctionsContributor==o.fvf&&b.heapFunctionsContributor==o.heap&&b.predicateAndWandSnapFunctionsContributor==o.paw&&b.magicWandSnapFunctionsContributor==o.wand
}
func(b *DefaultMainVerifierBase)requireOrdinarySourceMain(){if b.sourceMain!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier native entry held"})}}
