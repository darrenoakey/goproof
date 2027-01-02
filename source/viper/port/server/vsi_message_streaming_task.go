// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/MessageStreamingTask.scala

package server

import (
	"fmt"
	"sync"
	"time"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

// This class is a generic wrapper for a any sort of task a VerificationServer might
// work on.
//
// It has the following properties:
//  - implements callable and provides an artifact future that completes when the task terminates
//  - provides a reference to a queue actor.
//
//  The first serves the purpose of running the task concurrently. The second allows to
//  communicate from the verification process to the server.
type MessageStreamingTask[T,A any] interface {
	Post[A]
	Is_MessageStreamingTask()
	Call() T
	Artifact() JobFuture[T]
	FutureTask() FutureTask[T]
	CancelledBeforeStart() bool
	SetQueueActor(ActorRef)
	QueueActor() ActorRef
	EnqueueMessage(Envelope,*logging.Logger)
	RegisterTaskEnd(bool,*logging.Logger)
}

type MessageStreamingTaskBase[T,A any] struct {
	rt.SelfHolder
	artifactPromise rt.Lazy[*core.Promise[T]]
	futureTask rt.Lazy[FutureTask[T]]
	// guards `callableStarted` and thereby synchronizes starting the task against `cancelledBeforeStart`
	startSync sync.Mutex
	callableStarted bool // guarded by `startSync`
	queueActor ActorRef
	hasEnded bool

	newFutureTask func(func() T,func()) FutureTask[T]
}
func (m *MessageStreamingTaskBase[T,A]) InitMessageStreamingTask(self MessageStreamingTask[T,A], newFutureTask func(func() T,func()) FutureTask[T]) {
	m.InitSelf(self)
	m.newFutureTask=newFutureTask
}
func (*MessageStreamingTaskBase[T,A]) Is_MessageStreamingTask() {}
func (m *MessageStreamingTaskBase[T,A]) getArtifactPromise() *core.Promise[T] {
	return m.artifactPromise.Get(core.NewPromise[T])
}
func (m *MessageStreamingTaskBase[T,A]) Artifact() JobFuture[T] { return m.getArtifactPromise() }
func (m *MessageStreamingTaskBase[T,A]) FutureTask() FutureTask[T] {
	return m.futureTask.Get(func() FutureTask[T] {
		return m.newFutureTask(func() T {
			func() {
				m.startSync.Lock()
				defer m.startSync.Unlock()
				// a `FutureTask` remains in its initial state while the callable is executing, i.e. a
				// successful `cancel` alone cannot tell a task that will never run apart from a task that is
				// running right now. This handshake makes that distinction: `cancelledBeforeStart` observing
				// a cancelled task without `callableStarted` under this lock guarantees that this check has
				// not run yet and will fail once it does, i.e. that `call()` will never be invoked.
				if m.FutureTask().IsCancelled() { panic(CancellationException{}) }
				m.callableStarted=true
			}()
			return m.Self().(MessageStreamingTask[T,A]).Call()
		},func() {
			p:=m.getArtifactPromise()
			// artifactPromise.complete(Try(get()))
			var err error
			value,thrown:=rt.Try(func() T {
				v,e:=m.FutureTask().Value()
				err=e
				return v
			})
			if thrown!=nil { err=thrown }
			p.TryComplete(value,err)
		})
	})
}

// Returns true iff this task has been cancelled without its callable ever starting. A positive
// answer is stable: the callable is then guaranteed to never run. Callers may hence take over
// the cancelled task's cleanup duties that the callable would otherwise have performed, such as
// completing the task's message queue (see `JobActor`).
func (m *MessageStreamingTaskBase[T,A]) CancelledBeforeStart() bool {
	m.startSync.Lock()
	defer m.startSync.Unlock()
	return m.FutureTask().IsCancelled() && !m.callableStarted
}
func (m *MessageStreamingTaskBase[T,A]) SetQueueActor(actor ActorRef) {
	if m.queueActor!=nil { panic(rt.NewIllegalStateException("cannot set queue actor - a queue actor has already been set")) }
	m.queueActor=actor
}
// the actor managing this task's message queue; null until `setQueueActor` has been called
func (m *MessageStreamingTaskBase[T,A]) QueueActor() ActorRef { return m.queueActor }

// Sends massage to the attached actor.
//
// The actor receiving this message offers it to a queue. This offering returns a Future,
// which  will eventually indicate whether or not the offer was successful. This method is
// blocking, as it waits for the successful completion of such an offer.
func (m *MessageStreamingTaskBase[T,A]) EnqueueMessage(msg Envelope,logger *logging.Logger) {
	if m.hasEnded { panic(rt.NewIllegalStateException("cannot enqueue message - message streaming task's end has already been registered")) }
	logger.Trace(fmt.Sprintf("enqueueMessage: %s",rt.Str(msg)))
	// The actor replies with the queue's offer future; the ask timeout bounds only that reply.
	answer := jobFutureMapTo[JobFuture[QueueOfferResult]](m.queueActor.(AskActorRef).Ask(NewBackendReport(msg), 5000*time.Millisecond))
	// Scala's answer.flatten: await the combined result once, not the actor reply and the offer separately.
	currentOffer := jobFutureFlatMap(core.OnCallingThread, answer, func(offer JobFuture[QueueOfferResult]) JobFuture[QueueOfferResult] {
		return offer
	})
	defer func(){
		if ex:=recover(); ex!=nil {
			logger.Error(fmt.Sprintf("exception in enqueueMessage occurred: %s",rt.Str(ex)))
			// rethrow exception:
			panic(ex)
		}
	}()
	thread := core.TaskInterruptState(m.FutureTask())
	if _, err := core.InterruptibleValue(currentOffer, thread); err != nil {
		panic(err)
	}
}

// Notify the queue actor that the task has come to an end
//
// The actor receiving this message will close the queue.
//
// @param success indicates whether or not the task has ended as successfully.
func (m *MessageStreamingTaskBase[T,A]) RegisterTaskEnd(success bool,logger *logging.Logger) {
	if m.hasEnded { panic(rt.NewIllegalStateException("cannot register task end - message streaming task's end has already been registered")) }
	m.hasEnded=true
	logger.Trace(fmt.Sprintf("registerTaskEnd: %t",success))
	m.queueActor.Tell(NewFinalBackendReport(success))
}
