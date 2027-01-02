// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProverStdIO.stop selected started no-log normal path.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceZ3StopEffects struct{
    self *sourceZ3StopEffects;owner *sourceZ3ProverOwner
    monitor func(*Z3ProverStdIOImpl,func()bool)bool
    flush func(any)bool
    seconds func()(any,bool)
    waitFor func(any,int64,any)(result,known bool)
    closeReader,closeWriter func(any)bool
    removeShutdownHook func(any,any)(removed,known bool)
}
func(w *sourceZ3StopEffects)known(o *sourceZ3ProverOwner)bool{
    return w!=nil&&w.self==w&&w.owner==o&&w.monitor!=nil&&w.flush!=nil&&w.seconds!=nil&&w.waitFor!=nil&&w.closeReader!=nil&&w.closeWriter!=nil&&w.removeShutdownHook!=nil
}
func sourceZ3Stop(x *Z3ProverStdIOImpl,w *sourceZ3StopEffects)bool{
    if !sourceZ3ProverKnown(x)||!w.known(x.sourceStdIO){return false};o:=x.sourceStdIO
    run:=o.run
    if !run.known(){return false}
    // Original synchronized receiver before ordered flush/destroy/wait
    // then close and independent hook removal. Selected logfile null.
    return w.monitor(x,func()bool{
        if !w.flush(run.output){return false}
        if !run.effects.destroyForcibly(run.process){return false}
        seconds,k:=w.seconds();if !k||!run.effects.physicalKnown("TimeUnit.SECONDS",seconds){return false}
        if _,k:=w.waitFor(run.process,10,seconds);!k{return false} // actual boolean ignored
        if !w.closeReader(run.input)||!w.closeWriter(run.output){return false}
        runtime,k:=run.effects.runtime();if !k||!run.effects.physicalKnown("Runtime",runtime){return false}
        removed,k:=w.removeShutdownHook(runtime,run.hook);if !k{return false}
        run.hook=nil
        // Original stop ignores removal boolean; technical restart
        // qualification requires confirmed removal of old hook.
        run.restartAdmitted=removed
        // Original three independent fresh Seq() demands after hook null.
        if !o.effects.seqEmpty(){return false};o.decls=sourcewriterlist.Nil[Decl]()
        if !o.effects.seqEmpty(){return false};o.emits=sourcewriterlist.Nil[string]()
        if !o.effects.seqEmpty(){return false};o.preamble=sourcewriterlist.Nil[*DebugAxiom]()
        run.complete=false;run.stopped=true;return true
    })
}
func sourceZ3Reset(x *Z3ProverStdIOImpl,stop *sourceZ3StopEffects,start *sourceZ3StartEffects)bool{
    if !sourceZ3Stop(x,stop){return false};return sourceZ3StartCurrent(x,start)
}
