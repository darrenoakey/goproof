// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra BackendVerifier.scala:44–84, Silicon.scala:23–50.
// Dormant actual source native direct/chopped invocation ownership.
package backend

import (
    "sync"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/silicon"
    vpr "gobra-direct/viper/silver"
)

type ScopedBackendTerminalStatus uint8
const (
    ScopedBackendTerminalUnresolved ScopedBackendTerminalStatus=iota
    ScopedBackendNoDispatch
    ScopedBackendNativeTerminal
)

// One request's actual selected BackendVerifier.verify invocation. The
// zero value has not entered that source call and cannot establish no
// dispatch. Only actual selected backend code can register invocations
// or record their terminal evidence. Direct Silicon has no ViperServer
// stream; server/Carbon and global HyperMode callback lifetime remain
// unadmitted, never a synthetic native receipt.
type ScopedBackendTerminalTracker struct{
    mu sync.Mutex
    started,planned,closed,noDispatch bool
    native *Silicon
    expected int
    invocations []*scopedNativeBackendInvocation
}
type scopedNativeBackendInvocation struct{
    owner *ScopedBackendTerminalTracker
    verifier *Silicon
    programID string
    program *vpr.Program
    reporter *reporting.BacktranslatingReporter
    api *silicon.SiliconFrontendAPI
    terminal bool
}

func (t *ScopedBackendTerminalTracker) beginDispatch(){
    t.mu.Lock();defer t.mu.Unlock()
    if t.started{util.Violation("scoped backend dispatch already entered")}
    t.started=true
}
func (t *ScopedBackendTerminalTracker) plan(verifier ViperVerifier,n int,hyper bool){
    t.mu.Lock();defer t.mu.Unlock()
    if !t.started||t.planned||t.closed||n<0{util.Violation("scoped backend dispatch plan ownership")}
    // HyperMode installs a global deferred SIF callback; its complete
    // terminal/report lifetime is not proved by native task completion.
    if s,ok:=verifier.(*Silicon);ok&&!hyper{t.native=s}
    t.expected=n
    t.planned=true
}
func (t *ScopedBackendTerminalTracker) finishNoDispatch(){
    t.mu.Lock();defer t.mu.Unlock()
    if !t.started||t.planned||t.closed{util.Violation("scoped backend no-dispatch ownership")}
    // Actual selectViperBackend returned error before Create or dispatch.
    t.noDispatch=true
    t.closed=true
}
func (t *ScopedBackendTerminalTracker) finishDispatch(){
    t.mu.Lock();defer t.mu.Unlock()
    if !t.started||!t.planned||t.closed{util.Violation("scoped backend dispatch completion ownership")}
    t.closed=true
}
// SourceBackendEntered is an observation of this exact dispatch entry,
// not by itself a terminal certificate. Only the actual completed upstream
// source producer tree can prove that no future entry is possible.
func (t *ScopedBackendTerminalTracker) SourceBackendEntered()bool{
    t.mu.Lock();defer t.mu.Unlock()
    return t.started
}
func (t *ScopedBackendTerminalTracker) TerminalStatus()ScopedBackendTerminalStatus{
    t.mu.Lock();defer t.mu.Unlock()
    if !t.closed{return ScopedBackendTerminalUnresolved}
    if t.noDispatch{return ScopedBackendNoDispatch}
    if t.native==nil||len(t.invocations)!=t.expected{return ScopedBackendTerminalUnresolved}
    // A selected direct-Silicon chopped plan can contain zero programs;
    // NewSilicon constructed only the Gobra wrapper, no native API call.
    if t.expected==0{return ScopedBackendNoDispatch}
    for _,i:=range t.invocations{
        if i.api==nil||!i.terminal{return ScopedBackendTerminalUnresolved}
    }
    return ScopedBackendNativeTerminal
}

func dispatchWithNativeTerminal(vv ViperVerifier,programID string,rep vpr.Reporter,program *vpr.Program,
    executor util.GobraExecutionContext,t *ScopedBackendTerminalTracker,
) reporting.IntermediateVerifierResult[vpr.VerificationResult]{
    if t==nil{return vv.Verify(programID,rep,program,executor)}
    t.mu.Lock()
    native:=t.native
    if native==nil{t.mu.Unlock();return vv.Verify(programID,rep,program,executor)}
    reporter,valid:=rep.(*reporting.BacktranslatingReporter)
    if vv!=native||!valid||!t.planned||t.closed||len(t.invocations)>=t.expected||program==nil||reporter==nil{
        t.mu.Unlock()
        util.Violation("scoped native backend dispatch occurrence")
    }
    invocation:=&scopedNativeBackendInvocation{owner:t,verifier:native,programID:programID,program:program,reporter:reporter}
    t.invocations=append(t.invocations,invocation)
    t.mu.Unlock()
    return native.verifyWithNativeTerminal(programID,rep,program,executor,invocation)
}
func (i *scopedNativeBackendInvocation) matches(s *Silicon,programID string,program *vpr.Program,rep vpr.Reporter)bool{
    reporter,ok:=rep.(*reporting.BacktranslatingReporter)
    return i!=nil&&i.owner!=nil&&s==i.verifier&&programID==i.programID&&program==i.program&&ok&&reporter==i.reporter
}
func (i *scopedNativeBackendInvocation) bindAPI(api *silicon.SiliconFrontendAPI){
    i.owner.mu.Lock();defer i.owner.mu.Unlock()
    if api==nil||i.api!=nil{util.Violation("scoped native backend API occurrence")}
    i.api=api
}
func (i *scopedNativeBackendInvocation) observeTerminal(api *silicon.SiliconFrontendAPI){
    // Query actual selected API on the owning callback stack, not a
    // repeated lookup, separate instance or inferred Future completion.
    terminal:=api.ScopedNativeInvocationTerminal()
    i.owner.mu.Lock();defer i.owner.mu.Unlock()
    if api!=i.api||i.terminal{util.Violation("scoped native backend terminal occurrence")}
    i.terminal=terminal
}
