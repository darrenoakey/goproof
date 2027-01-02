// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original concrete stock Z3 StdIO prover constructor, selected debug false.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceZ3ProverNewEffects struct{
    self *sourceZ3ProverNewEffects;class func()bool
    debugging func()(bool,bool)
    seqEmpty func()bool
    module *sourceStdIOProverModuleWitness
    reporterKnown func(silver.Reporter)bool
    reporterSame func(silver.Reporter,silver.Reporter)(bool,bool)
}
func(w *sourceZ3ProverNewEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.debugging!=nil&&w.seqEmpty!=nil&&w.module.known()&&w.reporterKnown!=nil&&w.reporterSame!=nil}
type sourceZ3ProverOwner struct{
    self *Z3ProverStdIOImpl;base *ProverStdIOBase;effects *sourceZ3ProverNewEffects
    uniqueId string;converter *TermToSMTLib2Converter;ids *DefaultIdentifierFactory;reporter silver.Reporter
    debug bool;preamble sourcewriterlist.List[*DebugAxiom]
    decls sourcewriterlist.List[Decl];emits sourcewriterlist.List[string]
    run *sourceZ3RunOwner
    lifecycle *sourceZ3LifecycleEffects
    module *sourceStdIOProverModule;name,environment,staticPreamble string
    minVersion *Version;maxVersion sourceoption.Option[*Version]
    dependencies sourcewriterlist.List[*silver.DefaultDependency];args,seeds sourcewriterlist.List[string]
}
type sourceZ3ProverNewToken struct{self *sourceZ3ProverNewToken;effects *sourceZ3ProverNewEffects;used bool}
func sourceZ3ProverNewDemand(w *sourceZ3ProverNewEffects)(*sourceZ3ProverNewToken,bool){
    if !w.known()||!w.class(){return nil,false};t:=&sourceZ3ProverNewToken{effects:w};t.self=t;return t,true
}
func sourceZ3ProverConstruct(t *sourceZ3ProverNewToken,uniqueId string,c *TermToSMTLib2Converter,ids *DefaultIdentifierFactory,r silver.Reporter)(*Z3ProverStdIOImpl,bool){
    if t==nil||t.self!=t||t.used||!t.effects.known()||!sourceSMTTermConverterKnown(c)||!sourceDefaultIdentifierFactoryKnown(ids)||!t.effects.reporterKnown(r){return nil,false}
    t.used=true;w:=t.effects
    x:=&Z3ProverStdIOImpl{};x.InitSelf(x);b:=&x.ProverStdIOBase
    o:=&sourceZ3ProverOwner{self:x,base:b,effects:w,uniqueId:uniqueId,converter:c,ids:ids,reporter:r}
    b.uniqueId,b.termConverter,b.identifierFactory,b.reporter=uniqueId,c,ids,r
    // Original inherited ProverLike eager debugMode config then Seq().
    debug,k:=w.debugging();if !k||debug{return nil,false};o.debug=debug;b.debugMode=debug
    if !w.seqEmpty(){return nil,false};o.preamble=sourcewriterlist.Nil[*DebugAxiom]()
    // LazyLogging logger stays untouched, then actual abstract
    // ProverStdIO body with null process/writers and ordered fields.
    b.pushPopScopeDepth=0;b.lastTimeout=-1
    if !w.seqEmpty(){return nil,false};o.decls=sourcewriterlist.Nil[Decl]()
    if !w.seqEmpty(){return nil,false};o.emits=sourcewriterlist.Nil[string]()
    b.proverLabelId=0
    // Original independent stable companion receiver/access for each
    // concrete Z3 field, retained exact source singleton vals.
    m,k:=sourceStdIOProverModuleValue("Z3",w.module);if !k{return nil,false};o.module=m;o.name=m.name
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.minVersion=m.minVersion
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.maxVersion=m.maxVersion
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.environment=m.environment
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.dependencies=m.dependencies
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.staticPreamble=m.staticPreamble
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.args=m.startUpArgs
    m,k=sourceStdIOProverModuleValue("Z3",w.module);if !k||m!=o.module{return nil,false};o.seeds=m.randomizeSeedsOptions
    // Publish only after complete constructor, no physical process or
    // native collection/logger projection has been fabricated.
    b.sourceStdIO=o
    return x,sourceZ3ProverKnown(x)
}
func sourceZ3ProverKnown(x *Z3ProverStdIOImpl)bool{
    if x==nil||x.Self()!=x||x.sourceStdIO==nil{return false};o:=x.sourceStdIO;b:=&x.ProverStdIOBase
    if !o.effects.known(){return false};same,k:=o.effects.reporterSame(b.reporter,o.reporter);if !k||!same{return false}
    if o.self!=x||o.base!=b||!o.effects.known()||!sourceSMTTermConverterKnown(o.converter)||!sourceDefaultIdentifierFactoryKnown(o.ids)||!o.effects.reporterKnown(o.reporter)||o.debug||
       b.uniqueId!=o.uniqueId||b.termConverter!=o.converter||b.identifierFactory!=o.ids||b.debugMode||b.logger!=nil||b.preambleAssumptions!=nil||b.allDecls!=nil||b.allEmits!=nil||
       b.prover!=nil||b.proverShutdownHook!=nil||b.input!=nil||b.output!=nil||b.logfileWriter!=nil||b.proverPath!=nil||b.pushPopScopeDepth!=0||b.lastTimeout!=-1||b.proverLabelId!=0||b.lastModel!=nil||b.lastReasonUnknown!=nil||x.name!=""||x.minVersion!=nil||x.maxVersion.IsDefined()||x.exeEnvironmentalVariable!=""||x.dependencies!=nil||x.staticPreamble!=""||x.startUpArgs!=nil||x.randomizeSeedsOptions!=nil||
       !o.preamble.Known()||!o.preamble.IsEmpty()||!o.decls.Known()||!o.decls.IsEmpty()||!o.emits.Known()||!o.emits.IsEmpty()||!sourceStdIOProverModuleKnown(o.module)||o.module.witness!=o.effects.module{return false}
    m:=o.module
    dep,k:=sourcewriterlist.Same(o.dependencies,m.dependencies);if !k||!dep{return false};args,k:=sourcewriterlist.Same(o.args,m.startUpArgs);if !k||!args{return false};seeds,k:=sourcewriterlist.Same(o.seeds,m.randomizeSeedsOptions);if !k||!seeds{return false}
    return o.name==m.name&&o.minVersion==m.minVersion&&sourceoption.Same(o.maxVersion,m.maxVersion)&&o.environment==m.environment&&o.staticPreamble==m.staticPreamble
}
func(b *ProverStdIOBase)requireOrdinaryStdIO(){if b.sourceStdIO!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Z3 StdIO native/effect entry held"})}}
func sourceStdIOProverLikeNativeGuard(b *ProverLikeBase){if b!=nil{if sourceAggregateMarker(b)!=nil{sourceAggregateUnavailable()};if x,k:=b.Self().(*Z3ProverStdIOImpl);k&&x!=nil{x.requireOrdinaryStdIO()}}}
