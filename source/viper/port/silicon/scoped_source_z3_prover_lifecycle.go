// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original actual selected concrete Z3 source lifecycle and public source operations.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceZ3LifecycleEffects struct{
    self *sourceZ3LifecycleEffects;owner *sourceZ3ProverOwner
    start *sourceZ3StartEffects;stop *sourceZ3StopEffects
    operationFactory func(*sourceZ3RunOwner)(*sourceZ3OperationEffects,bool)
    disableNL func()(sourceoption.Option[bool],bool)
    saturationCompanion func()bool
    compileVersionRegex func(string)(any,bool)
    extractVersion func(any,string)(text string,matched bool,known bool)
    versionCompanion func()bool
}
func(w *sourceZ3LifecycleEffects)known(o *sourceZ3ProverOwner)bool{
    return w!=nil&&w.self==w&&w.owner==o&&w.start.known(o)&&w.stop.known(o)&&w.operationFactory!=nil&&w.disableNL!=nil&&w.saturationCompanion!=nil&&w.compileVersionRegex!=nil&&w.extractVersion!=nil&&w.versionCompanion!=nil
}
func sourceZ3BindLifecycle(x *Z3ProverStdIOImpl,w *sourceZ3LifecycleEffects)bool{
    if !sourceZ3ProverKnown(x)||!w.known(x.sourceStdIO)||x.sourceStdIO.lifecycle!=nil||x.sourceStdIO.run!=nil{return false}
    x.sourceStdIO.lifecycle=w;return true
}
func(b *ProverStdIOBase)sourceStdIOUnavailable(){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source Z3 lifecycle/operation unavailable"})}
func(b *ProverStdIOBase)sourceStdIOSelectedSelf()*Z3ProverStdIOImpl{
    if b==nil||b.sourceStdIO==nil||b.sourceStdIO.base!=b||b.Self()!=b.sourceStdIO.self||!sourceZ3ProverKnown(b.sourceStdIO.self){b.sourceStdIOUnavailable()}
    return b.sourceStdIO.self
}
func sourceZ3StartBound(x *Z3ProverStdIOImpl)bool{
    if !sourceZ3ProverKnown(x){return false};o:=x.sourceStdIO;w:=o.lifecycle
    if !w.known(o)||!sourceZ3StartCurrent(x,w.start){return false}
    // Technical actual IO binding for the newly complete owner; no
    // original solver input/output/effect is invoked here.
    ops,k:=w.operationFactory(o.run);return k&&sourceZ3BindOperations(x,ops)
}
func sourceZ3StopBound(x *Z3ProverStdIOImpl)bool{
    if !sourceZ3ProverKnown(x){return false};o:=x.sourceStdIO;w:=o.lifecycle
    return w.known(o)&&sourceZ3Stop(x,w.stop)
}
func sourceZ3BoundOperations(x *Z3ProverStdIOImpl)(*sourceZ3OperationEffects,bool){
    if !sourceZ3ProverKnown(x){return nil,false};o:=x.sourceStdIO
    if !o.lifecycle.known(o)||!o.run.known(){return nil,false};ops:=o.run.operations
    return ops,ops.known(o.run)
}
func sourceZ3BoundVersion(x *Z3ProverStdIOImpl)(*Version,bool){
    ops,k:=sourceZ3BoundOperations(x);if !k{return nil,false};o:=x.sourceStdIO;w:=o.lifecycle
    // Original local regex literal .r before writeLine, direct input
    // readLineFromInput instead of ordinary readLine lower/warning loop.
    regex,k:=w.compileVersionRegex(`\(?\s*:version\s+"(.*?)(?:\s*-.*?)?"\)?`);if !k||regex==nil{return nil,false}
    if !sourceZ3WriteLine(o.run,"(get-info :version)",ops){return nil,false}
    line,null,k:=ops.readLine(o.run.input);if !k||null{return nil,false}
    // Original comment(line) no log body unforced.
    text,matched,k:=w.extractVersion(regex,line);if !k||!matched||!w.versionCompanion(){return nil,false}
    return sourceNewVersion(text)
}
func sourceZ3BoundEmitAll(x *Z3ProverStdIOImpl,contents sourcewriterlist.List[string])bool{
    ops,k:=sourceZ3BoundOperations(x);if !k||!contents.Known(){return false}
    // Original inherited ProverLike.emit(Iterable): actual List foreach.
    return sourcewriterlist.Forall(contents,func(s string)bool{return sourceZ3ProverEmit(x,s,ops)})
}
func sourceZ3BoundEmitSettings(x *Z3ProverStdIOImpl,contents sourcewriterlist.List[string])bool{
    if !sourceZ3BoundEmitAll(x,contents){return false}
    // Original independent current Config.disableNL.getOrElse(false).
    cfg,k:=x.sourceStdIO.lifecycle.disableNL();if !k||!cfg.Known(){return false}
    if cfg.IsEmpty()||!cfg.Get(){return true}
    // Original comment literal by-name not forced selected no-log.
    ops,k:=sourceZ3BoundOperations(x);if !k{return false};run:=x.sourceStdIO.run
    return sourceZ3WriteLine(run,"(set-option :smt.arith.nl false)",ops)&&sourceZ3ReadSuccess(run,ops)
}
func sourceZ3BoundSaturate(x *Z3ProverStdIOImpl,data sourceoption.Option[*ProverStateSaturationTimeout])bool{
    ops,k:=sourceZ3BoundOperations(x);if !k||!data.Known(){return false}
    if data.IsEmpty(){return true}
    timeout:=data.Get();if !sourceStateSaturationTimeoutKnown(timeout)||!x.sourceStdIO.lifecycle.saturationCompanion(){return false}
    // Actual case extractor fresh Some pair, timeout then comment.
    fields:=sourceoption.Some(&struct{timeout int32;comment string}{timeout.sourceTimeout.timeout,timeout.Comment()}).Get()
    _=fields.comment // original comment interpolation by-name not forced
    run:=x.sourceStdIO.run
    if !sourceZ3SetTimeout(run,sourceoption.Some(fields.timeout),ops)||!sourceZ3WriteLine(run,"(check-sat)",ops){return false}
    _,k=sourceZ3ReadLine(run,ops);return k
}
