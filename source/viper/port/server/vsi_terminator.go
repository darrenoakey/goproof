// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/Terminator.scala

package server

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// --- Actor: Terminator ---

type TerminatorObjT struct{ terminatorCounter atomic.Int32 }
var TerminatorObj = &TerminatorObjT{}

type ExitT struct{ _ byte }
var Exit = &ExitT{}
func (*ExitT) ProductPrefix() string { return "Exit" }
func (*ExitT) ProductElements() []any { return nil }

type WatchJobQueue struct {
	jid JobId
	handle JobHandle
}
func NewWatchJobQueue(jid JobId, handle JobHandle) *WatchJobQueue { return &WatchJobQueue{jid,handle} }
func (w *WatchJobQueue) Jid() JobId { return w.jid }
func (w *WatchJobQueue) Handle() JobHandle { return w.handle }
func (*WatchJobQueue) ProductPrefix() string { return "WatchJobQueue" }
func (w *WatchJobQueue) ProductElements() []any { return []any{w.jid,w.handle} }

// Each server start creates a new Terminator actor. Akka does not like non-unique actor names.
// Thus, we increment a counter to ensure unique names for our Terminator actors even though at no point
// two of them should be active.
// Without this counter, the issue of non-unique actor names occurs in testing contexts as, e.g. in Gobra's tests,
// we start a new ViperServer instance for each testcase that needs it.
func (o *TerminatorObjT) GetNextTerminatorName() string {
	return fmt.Sprintf("terminator%d", o.terminatorCounter.Add(1)-1)
}
func (o *TerminatorObjT) Props[R any](astJobs *JobPool[*AstJobId,*AstHandle[R]], verJobs *JobPool[*VerJobId,*VerHandle],
	bindingFuture rt.Option[JobFuture[ServerBinding]], ctx VerificationExecutionContext) ActorProps {
	return ActorProps{Create:func() Actor { return NewTerminator(astJobs,verJobs,bindingFuture,ctx) }}
}

// The job pools are currently unused; they are kept as parameters for the not yet implemented
// handling of [[Terminator.WatchJobQueue]] messages.
type Terminator[R any] struct {
	bindingFuture rt.Option[JobFuture[ServerBinding]]
	ctx VerificationExecutionContext
}
func NewTerminator[R any](_ *JobPool[*AstJobId,*AstHandle[R]], _ *JobPool[*VerJobId,*VerHandle],
	bindingFuture rt.Option[JobFuture[ServerBinding]], ctx VerificationExecutionContext) *Terminator[R] {
	return &Terminator[R]{bindingFuture:bindingFuture,ctx:ctx}
}
func (t *Terminator[R]) Ctx() VerificationExecutionContext { return t.ctx }
func (t *Terminator[R]) Receive(_ ActorContext,msg any) bool {
	if _,ok:=msg.(*ExitT); !ok { return false }
	if bindingFuture,ok:=t.bindingFuture.Unpack(); ok {
		go func(){
			<-bindingFuture.Done()
			t.ctx.Execute(func(){
				if binding,err:=bindingFuture.Value(); err==nil {
					binding.Unbind() // Trigger unbinding from the port.
				}
			})
		}()
	}
	// note that the execution context is NOT terminated such that clients
	// have better control over when the execution context should be terminated
	return true
}

// ServerBinding is the narrow Http.ServerBinding adapter used by Terminator.
type ServerBinding interface { Unbind() UnitFuture }
