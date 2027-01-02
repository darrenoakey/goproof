// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProverStdIO start/createProverInstance selected no log,
// no user args. Original physical effect authorities mandatory.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceZ3StartEffects struct{
    self *sourceZ3StartEffects;owner *sourceZ3ProverOwner
    currentArgs func()(sourceoption.Option[string],bool)
    outputProverLog func()(bool,bool)
    z3Exe func()(string,bool)
    pathsGet func(string)(any,bool)
    pathString func(any)(string,bool)
    confirm func(silver.Reporter,string)bool
    loggerDebug func(*Z3ProverStdIOImpl,string)bool
    toFile func(any)(any,bool)
    isFile,canExecute func(any)(bool,bool)
    getPath func(any)(string,bool)
    emptyStringArray func()(any,bool)
    // Actual source varargs composition, original +: and ++: then
    // Scala Array wrap; no Go command-line reconstruction inferred.
    processArgs func(string,sourcewriterlist.List[string],any)(any,bool)
    class func(string)bool
    newProcessBuilder func(any)(any,bool)
    redirectErrorStream func(any,bool)bool
    startBuilder func(any)(any,bool)
    processInput,processOutput func(any)(any,bool)
    newInputStreamReader,newBufferedReader func(any)(any,bool)
    newOutputStreamWriter,newBufferedWriter func(any)(any,bool)
    newPrintWriter func(any,bool)(any,bool)
    anonymousHookClass func()bool
    newThread func(func()bool)(any,bool)
    processAlive func(any)(bool,bool)
    destroyForcibly func(any)bool
    runtime func()(any,bool)
    addShutdownHook func(any,any)bool
    physicalKnown func(string,any)bool
}
func(w *sourceZ3StartEffects)known(o *sourceZ3ProverOwner)bool{
    return w!=nil&&w.self==w&&w.owner==o&&w.currentArgs!=nil&&w.outputProverLog!=nil&&w.z3Exe!=nil&&w.pathsGet!=nil&&w.pathString!=nil&&w.confirm!=nil&&w.loggerDebug!=nil&&
        w.toFile!=nil&&w.isFile!=nil&&w.canExecute!=nil&&w.getPath!=nil&&w.emptyStringArray!=nil&&w.processArgs!=nil&&w.class!=nil&&w.newProcessBuilder!=nil&&w.redirectErrorStream!=nil&&w.startBuilder!=nil&&
        w.processInput!=nil&&w.processOutput!=nil&&w.newInputStreamReader!=nil&&w.newBufferedReader!=nil&&w.newOutputStreamWriter!=nil&&w.newBufferedWriter!=nil&&w.newPrintWriter!=nil&&
        w.anonymousHookClass!=nil&&w.newThread!=nil&&w.processAlive!=nil&&w.destroyForcibly!=nil&&w.runtime!=nil&&w.addShutdownHook!=nil&&w.physicalKnown!=nil
}
type sourceZ3RunOwner struct{
    self *sourceZ3RunOwner;prover *sourceZ3ProverOwner;effects *sourceZ3StartEffects
    scope,timeout,label int32;path,process,input,output,hook any
    complete,stopped,restartAdmitted bool
    operations *sourceZ3OperationEffects
}
func(source *sourceZ3RunOwner)known()bool{
    return source!=nil&&source.self==source&&source.prover!=nil&&source.prover.run==source&&source.effects.known(source.prover)&&source.complete&&!source.stopped&&
        source.effects.physicalKnown("Path",source.path)&&source.effects.physicalKnown("Process",source.process)&&source.effects.physicalKnown("BufferedReader",source.input)&&
        source.effects.physicalKnown("PrintWriter",source.output)&&source.effects.physicalKnown("Thread",source.hook)
}
func sourceZ3StartCurrent(x *Z3ProverStdIOImpl,w *sourceZ3StartEffects)bool{
    if !sourceZ3ProverKnown(x)||!w.known(x.sourceStdIO){return false}
    // Original no-argument start first current Config.proverArgs.
    args,k:=w.currentArgs();if !k||!args.Known(){return false};return sourceZ3StartWithArgs(x,args,w)
}
func sourceZ3StartWithArgs(x *Z3ProverStdIOImpl,args sourceoption.Option[string],w *sourceZ3StartEffects)bool{
    if !sourceZ3ProverKnown(x)||!w.known(x.sourceStdIO)||!args.Known(){return false};o:=x.sourceStdIO
    // Original hook guard; selected first start only. Partial and
    // duplicate starts cannot certify a complete source process.
    var old *sourceZ3RunOwner
    if o.run!=nil{if !o.run.stopped||!o.run.restartAdmitted||o.run.hook!=nil{return false};old=o.run}
    run:=&sourceZ3RunOwner{prover:o,effects:w,scope:0,timeout:-1}
    // Original restart retains prior closed fields until independently
    // overwritten; proverLabelId is not reset by start.
    if old!=nil{run.path,run.process,run.input,run.output,run.label=old.path,old.process,old.input,old.output,old.label}
    run.self=run;o.run=run
    log,k:=w.outputProverLog();if !k||log{return false} // selected original null logfile
    executable,k:=w.z3Exe();if !k{return false}
    run.path,k=w.pathsGet(executable);if !k||!w.physicalKnown("Path",run.path){return false}
    run.process,k=sourceZ3CreateProcess(run,args);if !k{return false}
    // Original outer new class before nested reader/class and actual
    // Process.getInputStream. Assign input before independent writer.
    if !w.class("java.io.BufferedReader")||!w.class("java.io.InputStreamReader"){return false}
    in,k:=w.processInput(run.process);if !k||!w.physicalKnown("InputStream",in){return false}
    reader,k:=w.newInputStreamReader(in);if !k||!w.physicalKnown("InputStreamReader",reader){return false}
    run.input,k=w.newBufferedReader(reader);if !k||!w.physicalKnown("BufferedReader",run.input){return false}
    if !w.class("java.io.PrintWriter")||!w.class("java.io.BufferedWriter")||!w.class("java.io.OutputStreamWriter"){return false}
    out,k:=w.processOutput(run.process);if !k||!w.physicalKnown("OutputStream",out){return false}
    writer,k:=w.newOutputStreamWriter(out);if !k||!w.physicalKnown("OutputStreamWriter",writer){return false}
    buffered,k:=w.newBufferedWriter(writer);if !k||!w.physicalKnown("BufferedWriter",buffered){return false}
    run.output,k=w.newPrintWriter(buffered,true);if !k||!w.physicalKnown("PrintWriter",run.output){return false}
    if !w.anonymousHookClass(){return false} // actual anonymous subclass and superclass initialization witness
    run.hook,k=w.newThread(func()bool{
        // Original hook body remains deferred. Independently actual
        // process field demand before isAlive and then destroyForcibly.
        // Actual hook closes over outer ProverStdIO mutable process field.
        active:=run.prover.run;if active==nil{return false};process:=active.process;alive,k:=w.processAlive(process);if !k{return false};if !alive{return true};active=run.prover.run;if active==nil{return false};return w.destroyForcibly(active.process)
    });if !k||!w.physicalKnown("Thread",run.hook){return false}
    runtime,k:=w.runtime();if !k||!w.physicalKnown("Runtime",runtime)||!w.addShutdownHook(runtime,run.hook){return false}
    run.complete=true;return run.known()
}
func sourceZ3CreateProcess(run *sourceZ3RunOwner,args sourceoption.Option[string])(any,bool){
    if run==nil||run.self!=run||run.prover==nil||run.prover.run!=run||!run.effects.known(run.prover)||!args.Known(){return nil,false};w:=run.effects
    // Original message, independent report and lazy logger.
    path,k:=w.pathString(run.path);if !k{return nil,false};msg:="Starting prover at location '"+path+"'"
    if !w.confirm(run.prover.reporter,msg)||!w.loggerDebug(run.prover.self,msg){return nil,false}
    file,k:=w.toFile(run.path);if !k||!w.physicalKnown("File",file){return nil,false}
    yes,k:=w.isFile(file);if !k||!yes{return nil,false}
    yes,k=w.canExecute(file);if !k||!yes{return nil,false}
    if args.IsDefined(){return nil,false} // original positive user args split/report held
    user,k:=w.emptyStringArray();if !k||!w.physicalKnown("StringArray",user){return nil,false}
    if !w.class("java.lang.ProcessBuilder"){return nil,false}
    file,k=w.toFile(run.path);if !k||!w.physicalKnown("File",file){return nil,false}
    actual,k:=w.getPath(file);if !k{return nil,false}
    command,k:=w.processArgs(actual,run.prover.args,user);if !k||!w.physicalKnown("ProcessArgs",command){return nil,false}
    builder,k:=w.newProcessBuilder(command);if !k||!w.physicalKnown("ProcessBuilder",builder)||!w.redirectErrorStream(builder,true){return nil,false}
    process,k:=w.startBuilder(builder);return process,k&&w.physicalKnown("Process",process)
}
