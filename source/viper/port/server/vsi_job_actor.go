// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/JobActor.scala

package server

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// --- Actor: JobActor ---

type JobActorObjT struct{ _ byte }
var JobActorObj=&JobActorObjT{}
func (*JobActorObjT) Props[T,A any](id JobId) ActorProps {
	return ActorProps{Create:func() Actor{return NewJobActor[T,A](id)}}
}

type JobActor[T,A any] struct {
	id JobId
	astConstructionRequest_ StartProcessRequest[T,A]
	verificationRequest_ StartProcessRequest[T,A]
}
func NewJobActor[T,A any](id JobId) *JobActor[T,A] {return &JobActor[T,A]{id:id}}

func (a *JobActor[T,A]) interrupt(req StartProcessRequest[T,A]) bool {
	if req!=nil && !req.Task().FutureTask().IsDone() {
		req.Task().FutureTask().Cancel(true)
		a.completeQueueIfTaskNeverRan(req)
		return true
	}
	return false
}
func (a *JobActor[T,A]) resetTask(req StartProcessRequest[T,A]) {
	if req!=nil && !req.Task().FutureTask().IsDone() {
		req.Task().FutureTask().Cancel(true)
		a.completeQueueIfTaskNeverRan(req)
	}
}

// The message queue is normally completed by the running task (via `registerTaskEnd`). A task
// that is cancelled before it ever started will never do so, which would leave the queue --
// and thereby the job's message stream and its completion-triggered cleanup -- pending forever.
// Complete the queue on the task's behalf in that case; `cancelledBeforeStart` guarantees that
// the task can no longer start, i.e. that nobody else will complete the queue.
func (*JobActor[T,A]) completeQueueIfTaskNeverRan(req StartProcessRequest[T,A]) {
	if req.Task().CancelledBeforeStart() {
		// completing via the queue actor (mirroring `registerTaskEnd`) also stops that actor;
		// completing the queue directly would leak it. The queue actor is unset only for tasks
		// constructed outside `initializeProcess` (e.g. in unit tests):
		queueActor:=req.Task().QueueActor()
		if queueActor!=nil {queueActor.Tell(NewFinalBackendReport(false))} else {req.Queue().Complete()}
	}
}
func (a *JobActor[T,A]) resetAstConstructionTask() {
	a.resetTask(a.astConstructionRequest_)
	a.astConstructionRequest_=nil
}
func (a *JobActor[T,A]) resetVerificationTask() {
	a.resetTask(a.verificationRequest_)
	a.verificationRequest_=nil
}
func (a *JobActor[T,A]) Receive(ctx ActorContext,msg any) bool {
	switch req:=msg.(type) {
	// The type argument cannot be checked at runtime because of erasure. This is safe because this
	// actor only ever receives requests parameterized with its own type argument.
	case StartProcessRequest[T,A]:
		switch typed:=req.(type) {
		case *ConstructAst[T,A]:
			//println(">>> JobActor received request ConstructAst")
			a.resetAstConstructionTask()
			a.astConstructionRequest_=req
			req.Executor().Execute(req.Task().FutureTask().Run)
			ctx.Sender().Tell(NewAstHandle(ctx.Self(),req.Queue(),req.Publisher(),req.Task().Artifact()))
		case *Verify[T,A]:
			//println(">>> JobActor received request Verify")
			a.resetVerificationTask()
			a.verificationRequest_=typed
			req.Executor().Execute(typed.Task().FutureTask().Run)
			ctx.Sender().Tell(NewVerHandle(ctx.Self(),typed.Queue(),typed.Publisher(),typed.Prev_job_id()))
		default:panic(rt.NewMatchError(req))
		}
	case StopProcessRequest:
		var interrupted bool
		switch req.(type) {
		case *StopAstConstructionT:
			interrupted=a.interrupt(a.astConstructionRequest_)
		case *StopVerificationT:
			interrupted=a.interrupt(a.verificationRequest_)
		default:panic(rt.NewMatchError(req))
		}
		if interrupted {
			ctx.Sender().Tell(NewStopProcessReply(true,fmt.Sprintf("%s has been successfully interrupted.",a.id)))
		} else {
			// FIXME: Saying this is a potential vulnerability
			ctx.Sender().Tell(NewStopProcessReply(false,fmt.Sprintf("%s has already been finalized.",a.id)))
		}
	default:
		panic(rt.Throwable{Name:"java.lang.Exception",Msg:"JobActor: received unexpected message: "+rt.Str(msg)})
	}
	return true
}
