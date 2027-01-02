// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original stock-Z3 StdIO ordinary selected no-log, no debugger IO.
package silicon
import("strconv";"strings";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceZ3OperationEffects struct{
    self *sourceZ3OperationEffects;run *sourceZ3RunOwner
    println func(any,string)bool
    readLine func(any)(text string,isNull,known bool)
    lowercase func(string)(string,bool) // actual Java default Locale lower
    unsatCores func()(bool,bool)
    defaultTimeout func()(int32,bool)
    enableTimeBounds func()(bool,bool)
    resourcesPerMillis func()(int32,bool)
    // Actual current assertion mode getter and independent stable
    // enum pattern; only selected PushPop branch.
    assertionPushPop func()(bool,bool)
    currentMillis func()(int64,bool)
    counterexampleDefined func()(bool,bool)
    reportReasonUnknown func()(bool,bool)
    optionValue func(*sourceZ3RunOwner,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func(w *sourceZ3OperationEffects)inputsKnown(run *sourceZ3RunOwner)bool{
    return w!=nil&&w.self==w&&w.run==run&&run.known()&&w.println!=nil&&w.readLine!=nil&&w.lowercase!=nil&&w.unsatCores!=nil&&w.defaultTimeout!=nil&&w.enableTimeBounds!=nil&&
        w.resourcesPerMillis!=nil&&w.assertionPushPop!=nil&&w.currentMillis!=nil&&w.counterexampleDefined!=nil&&w.reportReasonUnknown!=nil
}
func(w *sourceZ3OperationEffects)known(run *sourceZ3RunOwner)bool{return w.inputsKnown(run)&&run.operations==w}
func sourceZ3BindOperations(x *Z3ProverStdIOImpl,w *sourceZ3OperationEffects)bool{
    if !sourceZ3ProverKnown(x)||!w.inputsKnown(x.sourceStdIO.run)||x.sourceStdIO.run.operations!=nil{return false};x.sourceStdIO.run.operations=w;return true
}
func sourceZ3OperationsInputs(x *Z3ProverStdIOImpl,w *sourceZ3OperationEffects)(*sourceZ3RunOwner,bool){
    if !sourceZ3ProverKnown(x)||!w.known(x.sourceStdIO.run){return nil,false};return x.sourceStdIO.run,true
}
func sourceZ3WriteLine(run *sourceZ3RunOwner,out string,w *sourceZ3OperationEffects)bool{
    if !w.known(run){return false}
    // Original logToFile null path followed by actual PrintWriter.println.
    return w.println(run.output,out)
}
func sourceZ3ReadLine(run *sourceZ3RunOwner,w *sourceZ3OperationEffects)(string,bool){
    if !w.known(run){return "",false}
    // Original readLineFromInput independent null exception check,
    // lowercase then optional comment (selected log nil).
    result,null,k:=w.readLine(run.input);if !k||null{return "",false}
    lower,k:=w.lowercase(result);if !k{return "",false}
    if lower!="success"{ /* original comment by-name not forced, log nil */ }
    warning:=strings.HasPrefix(result,"WARNING")
    // Positive warning/report/logger and profile parse remain held.
    if warning{return "",false}
    qi:=strings.HasPrefix(result,"[quantifier_instances]");if qi{return "",false}
    return result,true
}
func sourceZ3ReadSuccess(run *sourceZ3RunOwner,w *sourceZ3OperationEffects)bool{answer,k:=sourceZ3ReadLine(run,w);return k&&answer=="success"}
func sourceZ3ReadUnsat(run *sourceZ3RunOwner,w *sourceZ3OperationEffects)(bool,bool){
    answer,k:=sourceZ3ReadLine(run,w);if !k{return false,false}
    switch answer{case "unsat":return true,true;case "sat","unknown":return false,true};return false,false
}
func sourceZ3LabelOr(run *sourceZ3RunOwner,label sourceoption.Option[string],w *sourceZ3OperationEffects)(sourceoption.Option[string],bool){
    if !w.known(run)||!label.Known(){return sourceoption.None[string](),false}
    if label.IsDefined(){return label,true}
    enabled,k:=w.unsatCores();if !k{return sourceoption.None[string](),false};if !enabled{return sourceoption.None[string](),true}
    // Original nextProverLabel eager old signed Int, then increment.
    val:="prover_"+strconv.FormatInt(int64(run.label),10);run.label++;return sourceoption.Some(val),true
}
func sourceZ3WriteAssert(run *sourceZ3RunOwner,term string,label sourceoption.Option[string],w *sourceZ3OperationEffects)bool{
    if !w.known(run)||!label.Known(){return false}
    var cmd string
    if label.IsDefined(){cmd="(assert (! "+term+" :named "+label.Get()+"))"}else{cmd="(assert "+term+")"}
    return sourceZ3WriteLine(run,cmd,w)&&sourceZ3ReadSuccess(run,w)
}
func sourceZ3ProverEmit(x *Z3ProverStdIOImpl,text string,w *sourceZ3OperationEffects)bool{
    run,k:=sourceZ3OperationsInputs(x,w);if !k{return false}
    if x.sourceStdIO.debug{return false}
    return sourceZ3WriteLine(run,text,w)&&sourceZ3ReadSuccess(run,w)
}
func sourceZ3ProverDeclare(x *Z3ProverStdIOImpl,d Decl,w *sourceZ3OperationEffects)bool{
    if _,k:=sourceZ3OperationsInputs(x,w);!k{return false}
    text,k:=sourceSMTConvertDecl(x.sourceStdIO.converter,d);if !k{return false}
    if x.sourceStdIO.debug{return false}
    return sourceZ3ProverEmit(x,text,w)
}
func sourceZ3ProverAssume(x *Z3ProverStdIOImpl,t Term,w *sourceZ3OperationEffects)bool{
    run,k:=sourceZ3OperationsInputs(x,w);if !k{return false}
    text,k:=sourceSMTConvertTerm(x.sourceStdIO.converter,t);if !k{return false}
    label,k:=sourceZ3LabelOr(run,sourceoption.None[string](),w);return k&&sourceZ3WriteAssert(run,text,label,w)
}
func sourceZ3SetTimeout(run *sourceZ3RunOwner,timeout sourceoption.Option[int32],w *sourceZ3OperationEffects)bool{
    if !w.known(run)||!timeout.Known(){return false}
    var t int32;var k bool;if timeout.IsDefined(){t=timeout.Get()}else{t,k=w.defaultTimeout();if !k{return false}}
    if run.timeout==t{return true};run.timeout=t
    bound,k:=w.enableTimeBounds();if !k{return false}
    var cmd string
    if !bound{per,k:=w.resourcesPerMillis();if !k{return false};cmd="(set-option :rlimit "+strconv.FormatInt(int64(t*per),10)+")"}else{cmd="(set-option :timeout "+strconv.FormatInt(int64(t),10)+")"}
    return sourceZ3WriteLine(run,cmd,w)&&sourceZ3ReadSuccess(run,w)
}
func sourceZ3Push(run *sourceZ3RunOwner,n int32,timeout sourceoption.Option[int32],w *sourceZ3OperationEffects)bool{
    if !sourceZ3SetTimeout(run,timeout,w){return false};run.scope+=n
    cmd:="(push)";if n!=1{cmd="(push "+strconv.FormatInt(int64(n),10)+")"}
    cmd+=" ; "+strconv.FormatInt(int64(run.scope),10)
    return sourceZ3WriteLine(run,cmd,w)&&sourceZ3ReadSuccess(run,w)
}
func sourceZ3Pop(run *sourceZ3RunOwner,n int32,w *sourceZ3OperationEffects)bool{
    if !w.known(run){return false}
    cmd:="(pop)";if n!=1{cmd="(pop "+strconv.FormatInt(int64(n),10)+")"}
    cmd+=" ; "+strconv.FormatInt(int64(run.scope),10);run.scope-=n
    return sourceZ3WriteLine(run,cmd,w)&&sourceZ3ReadSuccess(run,w)
}
func sourceZ3OnUnsat(run *sourceZ3RunOwner,w *sourceZ3OperationEffects)bool{
    if !w.known(run){return false}
    enabled,k:=w.unsatCores();if !k{return false};if !enabled{return true}
    if !sourceZ3WriteLine(run,"(get-unsat-core)",w){return false};_,k=sourceZ3ReadLine(run,w);return k
}
type sourceZ3AssertionResult struct{result bool;duration int64}
func sourceZ3AssertUsingPushPop(run *sourceZ3RunOwner,goal string,timeout sourceoption.Option[int32],label sourceoption.Option[string],w *sourceZ3OperationEffects)(*sourceZ3AssertionResult,bool){
    // Original push() default timeout None, then independent setTimeout
    // and assert negated goal before clock/check-sat.
    if !sourceZ3Push(run,1,sourceoption.None[int32](),w)||!sourceZ3SetTimeout(run,timeout,w){return nil,false}
    negated:="(not "+goal+")";actual,k:=sourceZ3LabelOr(run,label,w);if !k||!sourceZ3WriteAssert(run,negated,actual,w){return nil,false}
    start,k:=w.currentMillis();if !k||!sourceZ3WriteLine(run,"(check-sat)",w){return nil,false}
    result,k:=sourceZ3ReadUnsat(run,w);if !k{return nil,false};end,k:=w.currentMillis();if !k{return nil,false}
    if result{if !sourceZ3OnUnsat(run,w){return nil,false}}else{
        model,k:=w.counterexampleDefined();if !k||model{return nil,false}
        reason,k:=w.reportReasonUnknown();if !k||reason{return nil,false}
    }
    if !sourceZ3Pop(run,1,w){return nil,false};return &sourceZ3AssertionResult{result:result,duration:end-start},true
}
func sourceZ3ProverAssert(x *Z3ProverStdIOImpl,t Term,timeout sourceoption.Option[int32],w *sourceZ3OperationEffects)(bool,bool){
    run,k:=sourceZ3OperationsInputs(x,w);if !k||!timeout.Known(){return false,false}
    goal,k:=sourceSMTConvertTerm(x.sourceStdIO.converter,t);if !k{return false,false}
    push,k:=w.assertionPushPop();if !k||!push{return false,false}
    pair,k:=sourceZ3AssertUsingPushPop(run,goal,timeout,sourceoption.None[string](),w);if !k||pair==nil{return false,false}
    result,duration:=pair.result,pair.duration;_ = duration
    // Original duration and statistics comment by-name unforced in
    // selected no-log run. Positive logger/model/reason/modes held.
    return result,k
}
