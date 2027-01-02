// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual per-provider DefaultDecider constructor/module and selected
// original stock-Z3 createProver path.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceDefaultDeciderWitness struct{
    self *sourceDefaultDeciderWitness;provider *DefaultDeciderProviderBase
    ownerKnown func(DefaultDeciderProvider)bool
    providerSame func(DefaultDeciderProvider,DefaultDeciderProvider)(bool,bool)
    access func(*DefaultDeciderProviderBase)(first,known bool)
    mapEmpty func()(any,bool)
    mapSame func(any,any)(bool,bool)
    mapProjection func(any,*scala21318treeseqmap.ConfigTreeSeqMap)bool
    debuggerModule func()bool;terms *sourceBuiltinKeyAuthority
    z3Module *sourceStdIOProverModuleWitness;newProver *sourceZ3ProverNewEffects
    uniqueId func(DefaultDeciderProvider)(string,bool)
    converter func(DefaultDeciderProvider)(*TermToSMTLib2Converter,bool)
    ids func(DefaultDeciderProvider)(*DefaultIdentifierFactory,bool)
    reporter func(DefaultDeciderProvider)(silver.Reporter,bool)
    lifecycle func(*Z3ProverStdIOImpl)(*sourceZ3LifecycleEffects,bool)
    comparator *sourceVersionComparatorWitness
    confirm,warn func(silver.Reporter,string)bool
    loggerDebug,loggerWarn func(DefaultDeciderProvider,string)bool
}
func(w *sourceDefaultDeciderWitness)known(b *DefaultDeciderProviderBase)bool{
    if w==nil||w.self!=w||w.provider!=b||b==nil||w.ownerKnown==nil||w.providerSame==nil||w.access==nil||w.mapEmpty==nil||w.mapSame==nil||w.mapProjection==nil||w.debuggerModule==nil||!w.terms.known()||
        !w.z3Module.known()||!w.newProver.known()||w.newProver.module!=w.z3Module||w.uniqueId==nil||w.converter==nil||w.ids==nil||w.reporter==nil||w.lifecycle==nil||!w.comparator.known()||w.confirm==nil||w.warn==nil||w.loggerDebug==nil||w.loggerWarn==nil{return false}
    actual,k:=b.Self().(DefaultDeciderProvider);if !k{return false};same,k:=w.providerSame(actual,b.self_);return k&&same&&w.ownerKnown(actual)
}
type sourceDefaultDeciderOwner struct{
    self *DefaultDeciderT;base *AbstractDeciderBase;witness *sourceDefaultDeciderWitness
    mapIdentity,debugTypes any;debugger *scalachamp.SourceDistinctSet[Term]
    options *sourceDeciderOptionOwner
    prover *Z3ProverStdIOImpl
    start *sourceDeciderStartOwner
}
func sourceDefaultDeciderBind(b *DefaultDeciderProviderBase,w *sourceDefaultDeciderWitness)bool{
    if !w.known(b)||b.sourceDeciderWitness!=nil||b.deciderReady||b.decider!=nil{return false};b.sourceDeciderWitness=w;return true
}
func sourceDefaultDeciderKnown(x *DefaultDeciderT)bool{
    if x==nil||x.Self()!=x||x.sourceDecider==nil{return false};o:=x.sourceDecider;b:=&x.AbstractDeciderBase;w:=o.witness
    if w==nil||!w.known(w.provider)||w.provider.sourceDeciderWitness!=w||!w.provider.deciderReady||w.provider.decider!=x||
       o.self!=x||o.base!=b||b.self_!=x||b.sourceOptionOwner!=o.options||o.options==nil||o.options.owner!=b||o.mapIdentity==nil||o.debugTypes==nil||!o.debugger.Known()||o.debugger.Len()!=0||b.debuggerAssumedTerms!=nil||b.proverOptions.Len()!=0||b.proverResetOptions.Len()!=0||b.debugVariableTypes_.Len()!=0{return false}
    same,k:=w.providerSame(b.verifier,w.provider.self_);if !k||!same{return false}
    same,k=w.mapSame(o.mapIdentity,o.debugTypes);if !k||!same{return false}
    if o.start==nil{if b.pathConditions!=nil{return false}}else if !o.start.known(x){return false}
    if o.prover==nil{return b.prover_==nil};return b.prover_==o.prover&&sourceZ3ProverKnown(o.prover)
}
func sourceDefaultDeciderModule(b *DefaultDeciderProviderBase,w *sourceDefaultDeciderWitness)(*DefaultDeciderT,bool){
    if !w.known(b)||b.sourceDeciderWitness!=w{return nil,false}
    first,k:=w.access(b);if !k{return nil,false}
    if first{
        if b.deciderReady||b.decider!=nil{return nil,false}
        x:=&DefaultDeciderT{};base:=&x.AbstractDeciderBase;base.InitSelf(x);base.self_=x;base.verifier=b.self_
        // Original initial null prover/path/declared fields, two
        // independent actual package.Map.empty occurrences.
        options,k:=w.mapEmpty();if !k||options==nil{return nil,false}
        m:=scala21318treeseqmap.EmptyConfigMap();if !w.mapProjection(options,m){return nil,false}
        reset,k:=w.mapEmpty();if !k||reset==nil{return nil,false};same,k:=w.mapSame(options,reset);if !k||!same{return nil,false}
        resetMap:=scala21318treeseqmap.EmptyConfigMap();if !w.mapProjection(reset,resetMap){return nil,false}
        o:=&sourceDeciderOptionOwner{owner:base,options:m,reset:resetMap};base.sourceOptionOwner=o
        // Original eager mutable.Set.empty debuggerAssumedTerms then
        // independent Map.empty debugVariableTypes.
        if !w.debuggerModule(){return nil,false};debugger,k:=scalachamp.NewSourceDistinctSet(w.terms.axioms);if !k{return nil,false}
        debugTypes,k:=w.mapEmpty();if !k||debugTypes==nil{return nil,false};same,k=w.mapSame(options,debugTypes);if !k||!same{return nil,false}
        base.sourceDecider=&sourceDefaultDeciderOwner{self:x,base:base,witness:w,mapIdentity:options,debugTypes:debugTypes,debugger:debugger,options:o}
        b.decider=x;b.deciderReady=true
    }
    x,k:=b.decider.(*DefaultDeciderT);return x,k&&sourceDefaultDeciderKnown(x)
}
func(b *DefaultDeciderProviderBase)sourceDeciderProviderMarker()*sourceDefaultDeciderWitness{if b==nil{return nil};return b.sourceDeciderWitness}
func sourceDeciderProviderNativeGuard(p DefaultDeciderProvider){if actual,k:=p.(interface{sourceDeciderProviderMarker()*sourceDefaultDeciderWitness});k&&actual.sourceDeciderProviderMarker()!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDecider provider native constructor held"})}}
func(b *AbstractDeciderBase)requireOrdinarySourceDecider(){if b.sourceDecider!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source DefaultDecider native entry held"})}}
func(b *AbstractDeciderBase)sourceDeciderSelectedSelf()(*DefaultDeciderT,bool){
    if b==nil||b.sourceDecider==nil||b.sourceDecider.base!=b{return nil,false};x:=b.sourceDecider.self;return x,b.Self()==x&&sourceDefaultDeciderKnown(x)
}
func sourceDefaultDeciderGetProver(x *DefaultDeciderT,name string)(*Z3ProverStdIOImpl,bool){
    if !sourceDefaultDeciderKnown(x){return nil,false};w:=x.sourceDecider.witness
    // First stable original Z3 companion/name pattern. No fallback
    // to native CVC5/API or unknown prover branches.
    module,k:=sourceStdIOProverModuleValue("Z3",w.z3Module);if !k{return nil,false}
    same,k:=silver.SourceCauseStringEqual(module.name,name);if !k||!same{return nil,false}
    token,k:=sourceZ3ProverNewDemand(w.newProver);if !k{return nil,false}
    provider:=x.verifier
    id,k:=w.uniqueId(provider);if !k{return nil,false}
    c,k:=w.converter(provider);if !k{return nil,false}
    ids,k:=w.ids(provider);if !k{return nil,false}
    r,k:=w.reporter(provider);if !k{return nil,false}
    prover,k:=sourceZ3ProverConstruct(token,id,c,ids,r);if !k{return nil,false}
    life,k:=w.lifecycle(prover);if !k||!sourceZ3BindLifecycle(prover,life){return nil,false}
    return prover,true
}
func sourceDefaultDeciderCreateProver(x *DefaultDeciderT,name string,args sourceoption.Option[string])(sourceoption.Option[*silver.DependencyNotFoundError],bool){
    no:=sourceoption.None[*silver.DependencyNotFoundError]()
    if !sourceDefaultDeciderKnown(x)||!args.Known(){return no,false};o:=x.sourceDecider;w:=o.witness
    if o.prover!=nil{return no,false} // selected first create; duplicate-live replacement held
    prover,k:=sourceDefaultDeciderGetProver(x,name);if !k{return no,false}
    // Original _prover assignment before start(userArgsString).
    o.prover=prover;x.prover_=prover
    own:=prover.sourceStdIO;life:=own.lifecycle
    if !sourceZ3StartWithArgs(prover,args,life.start){return no,false}
    ops,k:=life.operationFactory(own.run);if !k||!sourceZ3BindOperations(prover,ops){return no,false}
    version,k:=sourceZ3BoundVersion(prover);if !k{return no,false}
    // Original path match and later name/path/version string arguments
    // retained before ordered interpolation & report/logger.
    pathProver,k:=x.Prover().(*Z3ProverStdIOImpl);if !k||pathProver!=prover||!sourceZ3ProverKnown(pathProver){return no,false}
    path:=pathProver.sourceStdIO.run.path;proverName:=own.name
    versionText:=version.sourceVersion.toString
    pathText,k:=life.start.pathString(path);if !k{return no,false}
    message:="Using "+proverName+" "+versionText+" located at "+pathText
    r,k:=w.reporter(x.verifier);if !k||!w.confirm(r,message)||!w.loggerDebug(x.verifier,message){return no,false}
    min:=own.minVersion
    cmp,k:=sourceVersionCompare(version,min,w.comparator);if !k{return no,false}
    if cmp<0{
        message="Expected at least "+own.name+" version "+own.minVersion.Version()+", but found "+version.sourceVersion.toString
        r,k=w.reporter(x.verifier);if !k||!w.warn(r,message)||!w.loggerWarn(x.verifier,message){return no,false}
    }
    // Actual selected Z3 maxVersion.fold(false) canonical None,
    // no comparator or warning callback.
    if !own.maxVersion.Known()||!own.maxVersion.IsEmpty(){return no,false}
    return no,true
}
