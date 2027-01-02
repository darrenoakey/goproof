// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/VerificationServer.scala

package server

import (
	"fmt"
	"time"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

type VerificationServerException interface {
	error
	Is_VerificationServerException()
}
type VerificationServerExceptionBase struct{ rt.Exception }
// InitVerificationServerException sets the class name reported by Throwable.toString.
func (b *VerificationServerExceptionBase) InitVerificationServerException(name string) {
	b.Exception = rt.Exception{Throwable: rt.NewThrowable(name, "")}
}
func (*VerificationServerExceptionBase) Is_VerificationServerException() {}

type JobNotFoundExceptionT struct{ VerificationServerExceptionBase }
var JobNotFoundException = newJobNotFoundException()
func newJobNotFoundException() *JobNotFoundExceptionT {
	e := &JobNotFoundExceptionT{}
	e.InitVerificationServerException("viper.server.vsi.JobNotFoundException$")
	return e
}
func (*JobNotFoundExceptionT) ProductPrefix() string { return "JobNotFoundException" }
func (*JobNotFoundExceptionT) ProductElements() []any { return nil }

type AstConstructionException interface {
	VerificationServerException
	Is_AstConstructionException()
}
type AstConstructionExceptionBase struct{ VerificationServerExceptionBase }
func (*AstConstructionExceptionBase) Is_AstConstructionException() {}

// VerificationServer provides state and process management functionality for verification servers.
//
// The server runs on Akka's actor system. This means that the entire server's state
// and process management are run by actors. The 3 actors in charge are:
//
//  1. Job Actor
//  2. Queue Actor
//  3. Terminator Actor
//
// The first two actors manage individual verification processes. I.e., on
// initializeVerificationProcess() and instance of each actor is created. The JobActor launches
// the actual VerificationTask, while the QueueActor acts as a middleman for communication
// between a VerificationTask's backend and the server. The Terminator Actor is in charge of
// terminating both individual processes and the server.
//
// The type member AST is the first type parameter; A is the message type of Post.
type VerificationServer[AST, A any] interface {
	Post[A]
	Is_VerificationServer()

	Executor() VerificationExecutionContext
	System() ActorSystem
	AskTimeout() time.Duration

	TermActor_() ActorRef
	SetTermActor_(ActorRef)

	Ast_id_fact() func(int) *AstJobId
	Ver_id_fact() func(int) *VerJobId

	Ast_jobs() *JobPool[*AstJobId, *AstHandle[rt.Option[AST]]]
	SetAst_jobs(*JobPool[*AstJobId, *AstHandle[rt.Option[AST]]])
	Ver_jobs() *JobPool[*VerJobId, *VerHandle]
	SetVer_jobs(*JobPool[*VerJobId, *VerHandle])

	IsRunning() bool
	SetIsRunning(bool)

	// Start configures an instance of VerificationServer.
	//
	// This function must be called before any other. Calling any other function before this one
	// will result in an IllegalStateException.
	// The returned future resolves when the server has been started.
	//
	// Note that a default implementation is provided in DefaultVerificationServerStart
	Start(active_jobs int) UnitFuture

	InitializeAstConstruction(task MessageStreamingTask[rt.Option[AST], A]) *AstJobId
	DiscardAstJob(jid *AstJobId)
	DiscardVerificationJobEagerly(jid *VerJobId)
	InitializeVerificationProcess(task_maybe_fut JobFuture[rt.Option[MessageStreamingTask[struct{}, A]]], ast_job_id_maybe rt.Option[*AstJobId]) *VerJobId
	StreamMessages(jid *VerJobId, clientActor ActorRef, include_ast bool) rt.Option[UnitFuture]
	StreamMessages2(jid *AstJobId, clientActor ActorRef) rt.Option[UnitFuture]
	InterruptAstConstruction(jid *AstJobId) JobFuture[bool]
	InterruptVerification(jid *VerJobId) JobFuture[bool]
	Stop() JobFuture[[]string]
	GetInterruptFutureList() JobFuture[[]string]
}

type VerificationServerBase[AST, A any] struct {
	rt.SelfHolder
	executor VerificationExecutionContext
	system ActorSystem
	termActor_ ActorRef
	ast_id_fact func(int) *AstJobId
	ver_id_fact func(int) *VerJobId
	ast_jobs *JobPool[*AstJobId, *AstHandle[rt.Option[AST]]]
	ver_jobs *JobPool[*VerJobId, *VerHandle]
	isRunning bool
}

// InitVerificationServer runs the trait body. executor is the abstract implicit val of the original.
func (b *VerificationServerBase[AST, A]) InitVerificationServer(self VerificationServer[AST, A], executor VerificationExecutionContext) {
	b.InitSelf(self)
	b.executor = executor
	b.system = executor.ActorSystem()
	b.ast_id_fact = NewAstJobId
	b.ver_id_fact = NewVerJobId
	b.isRunning = false
}
func (b *VerificationServerBase[AST, A]) self() VerificationServer[AST, A] { return b.Self().(VerificationServer[AST, A]) }
func (*VerificationServerBase[AST, A]) Is_VerificationServer() {}
func (b *VerificationServerBase[AST, A]) Executor() VerificationExecutionContext { return b.executor }
func (b *VerificationServerBase[AST, A]) System() ActorSystem { return b.system }
func (b *VerificationServerBase[AST, A]) TermActor_() ActorRef { return b.termActor_ }
func (b *VerificationServerBase[AST, A]) SetTermActor_(v ActorRef) { b.termActor_ = v }
func (b *VerificationServerBase[AST, A]) Ast_id_fact() func(int) *AstJobId { return b.ast_id_fact }
func (b *VerificationServerBase[AST, A]) Ver_id_fact() func(int) *VerJobId { return b.ver_id_fact }
func (b *VerificationServerBase[AST, A]) Ast_jobs() *JobPool[*AstJobId, *AstHandle[rt.Option[AST]]] { return b.ast_jobs }
func (b *VerificationServerBase[AST, A]) SetAst_jobs(v *JobPool[*AstJobId, *AstHandle[rt.Option[AST]]]) { b.ast_jobs = v }
func (b *VerificationServerBase[AST, A]) Ver_jobs() *JobPool[*VerJobId, *VerHandle] { return b.ver_jobs }
func (b *VerificationServerBase[AST, A]) SetVer_jobs(v *JobPool[*VerJobId, *VerHandle]) { b.ver_jobs = v }
func (b *VerificationServerBase[AST, A]) IsRunning() bool { return b.isRunning }
func (b *VerificationServerBase[AST, A]) SetIsRunning(v bool) { b.isRunning = v }

// VerificationServer_InitializeProcess books a job. R is the artifact type of the task,
// i.e. the existential type argument of the original MessageStreamingTask[_].
func VerificationServer_InitializeProcess[AST, A, R any, S JobId, T JobHandle](
	self VerificationServer[AST, A],
	pool *JobPool[S, T],
	task_maybe_fut JobFuture[rt.Option[MessageStreamingTask[R, A]]],
	discardOnCompletion bool,
	prev_job_id_maybe rt.Option[*AstJobId]) S {

	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}

	rt.Require(pool.NewJobsAllowed(), nil)

	// Ask the pool to book a new job using the above function
	// to construct Future[JobHandle] and Promise[AST] later on.
	return pool.BookNewJob(func(new_jid S) JobFuture[T] {
		onExecutor := self.Executor().Execute
		handle_fut := jobFutureFlatMap(onExecutor, task_maybe_fut, func(task_maybe rt.Option[MessageStreamingTask[R, A]]) JobFuture[any] {
			task, ok := task_maybe.Unpack()
			if !ok {
				// If there's no task, that means their prerequisite tasks haven't produced usable artifacts.
				// The sole purpose of this task is hence to hold the identifier of its predecessor.
				// We should remove this task from the job pool.
				pool.discardJob(new_jid)
				switch any(new_jid).(type) {
				case *VerJobId:
					return jobFutureSuccessful[any](NewVerHandle(nil, nil, nil, prev_job_id_maybe))
				case *AstJobId:
					// AST construction jobs have no prerequisite tasks and thus always come with a task.
					return jobFutureFailed[any](rt.NewIllegalStateException(fmt.Sprintf("No task available for AST construction job %s", new_jid)))
				default:
					panic(rt.NewMatchError(new_jid))
				}
			}

			// What we really want here is SourceQueueWithComplete[Envelope]
			// Publisher[Envelope] might be needed to create a stream later on,
			// but the publisher and the queue are synchronized are should be viewed
			// as different representation of the same concept.
			queue, publisher := runSourceQueue(10000)

			// This actor will be responsible for managing ONE queue,
			// whereas the JobActor can manage multiple tasks, all of which are related to some pipeline,
			// e.g.   [Text] ---> [AST] ---> [VerificationResult]
			//        '--- Task I ----'                         |
			//                    '---------- Task II ----------'
			message_actor := self.System().ActorOfNamed(QueueActorObj.Props(queue), fmt.Sprintf("%s--message_actor--%d", pool.Tag(), new_jid.Id()))
			task.SetQueueActor(message_actor)

			job_actor := self.System().ActorOfNamed(JobActorObj.Props[R, A](new_jid), fmt.Sprintf("%s_job_actor_%s", pool.Tag(), new_jid))

			// Register cleanup task: the job's actor has played its part once the job's message
			// queue has completed. Whether the job's slot is freed at that point as well is a
			// per-job-kind policy (`discardOnCompletion`): verification jobs are cleaned up
			// automatically, whereas AST jobs remain in the pool -- their artifact may still be
			// consumed by later verifications, i.e. their lifetime is managed by the frontend
			// (see `discardAstJob`).
			core.UnitFutureOnComplete(onExecutor, sourceQueueWatchCompletion(queue), func(any) {
				if discardOnCompletion {
					pool.discardJob(new_jid)
				}
				// we make sure that the job actor is killed, without leaving this up to clients that might forget
				// about doing so and, thus, leak job actors.
				// FIXME: we don't support reusing job actors across phases. Implementing this feature would
				// require killing the job actor only after the **last** job is completed in the pipeline.
				job_actor.Tell(core.PoisonPill)
			})

			var request any
			switch any(new_jid).(type) {
			case *AstJobId:
				request = NewConstructAst(task, queue, publisher, self.Executor())
			case *VerJobId:
				// TODO: Use factories for specializing the messages.
				// TODO: Clearly, there should be a clean separation between concrete job types
				// TODO: (AST Construction, Verification) and generic types (JobHandle).
				// The original also rejects a predecessor that is not an AstJobId
				// ("cannot map ... to expected type AstJobId"); that case is excluded by the type here.
				request = NewVerify(task, queue, publisher, prev_job_id_maybe, self.Executor())
			default:
				panic(rt.NewMatchError(new_jid))
			}
			return jobFutureMap(core.OnCallingThread, jobFutureMapTo[T](job_actor.(AskActorRef).Ask(request, self.AskTimeout())), func(handle T) any { return handle })
			// TODO avoid hardcoded parameters
		})
		return jobFutureMapTo[T](jobFutureRecover(onExecutor, handle_fut, func(e error) (any, bool) {
			if _, ok := e.(AstConstructionException); ok {
				// If the AST construction phase failed, remove the verification job handle
				// from the corresponding pool.
				msg := fmt.Sprintf("AST construction job %s resulted in a failure: %s", prev_job_id_maybe.Get(), rt.Str(e))
				fmt.Println(msg)
				pool.discardJob(new_jid)
				return struct{}{}, true // Unit: the subsequent mapTo fails with a ClassCastException.
			}
			if _, ok := e.(CancellationException); ok {
				// The AST construction task this job depends on has been cancelled (e.g. via
				// `interruptAstConstruction`), which fails its artifact future with a
				// CancellationException. The dependent job must be removed from the pool as well --
				// otherwise its slot would leak forever (no task ever runs for it, i.e. its queue is
				// never completed and the completion-triggered cleanup never fires):
				fmt.Println(fmt.Sprintf("AST construction job %s has been cancelled: %s", prev_job_id_maybe.Get(), rt.Str(e)))
				pool.discardJob(new_jid)
				return struct{}{}, true
			}
			return nil, false
		}))
	})
}

func (b *VerificationServerBase[AST, A]) InitializeAstConstruction(task MessageStreamingTask[rt.Option[AST], A]) *AstJobId {
	self := b.self()
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}

	if self.Ast_jobs().NewJobsAllowed() {
		return VerificationServer_InitializeProcess(self, self.Ast_jobs(), jobFutureSuccessful(rt.Some(task)), false, rt.None[*AstJobId]())
	}
	return NewAstJobId(-1) // Process Management running  at max capacity.
}

// DiscardAstJob discards the AST job identified by `jid`, freeing its slot while the job keeps running.
// Since AST jobs, unlike verification jobs, do not free their slot when their message queue
// completes, frontends must, thus, manage their lifetime by calling this function.
func (b *VerificationServerBase[AST, A]) DiscardAstJob(jid *AstJobId) {
	b.self().Ast_jobs().discardJob(jid)
}

// DiscardVerificationJobEagerly frees the slot of the verification job identified by `jid` immediately,
// neither waiting for the job to finish or tear down nor interrupting the job.
// Note that new jobs will be admitted to the freed slot, which will contend with this
// verification job.
// Calling this function by frontends is however optional as verification jobs automatically
// free their slot when their message queue completes.
func (b *VerificationServerBase[AST, A]) DiscardVerificationJobEagerly(jid *VerJobId) {
	b.self().Ver_jobs().discardJob(jid)
}

// InitializeVerificationProcess starts a verification process.
//
// As such, it accepts an instance of a VerificationTask, which it will pass to the JobActor.
func (b *VerificationServerBase[AST, A]) InitializeVerificationProcess(task_maybe_fut JobFuture[rt.Option[MessageStreamingTask[struct{}, A]]],
	ast_job_id_maybe rt.Option[*AstJobId]) *VerJobId {
	self := b.self()
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}

	if self.Ver_jobs().NewJobsAllowed() {
		return VerificationServer_InitializeProcess(self, self.Ver_jobs(), task_maybe_fut, true, ast_job_id_maybe)
	}
	return NewVerJobId(-1) // Process Management running  at max capacity.
}

// verHandleIsEmpty is the pattern VerHandle(null, null, null, _).
func verHandleIsEmpty(h *VerHandle) bool {
	return h.Job_actor() == nil && h.Queue() == nil && h.Publisher() == nil
}

// StreamMessages streams all messages generated by the Verification backend to some actor.
// If `include_ast` is set, this will also stream the AST messages.
//
// Deletes the JobHandle on completion.
func (b *VerificationServerBase[AST, A]) StreamMessages(jid *VerJobId, clientActor ActorRef, include_ast bool) rt.Option[UnitFuture] {
	type handles = rt.Tuple2[rt.Option[*AstHandle[rt.Option[AST]]], *VerHandle]
	self := b.self()
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}

	handle_future, ok := self.Ver_jobs().LookupJob(jid).Unpack()
	if !ok {
		// Verification job not found
		return rt.None[UnitFuture]()
	}
	onExecutor := self.Executor().Execute
	both := jobFutureFlatMap(onExecutor, handle_future, func(ver_handle *VerHandle) JobFuture[handles] {
		withoutAst := func() JobFuture[handles] {
			return jobFutureSuccessful(rt.T2(rt.None[*AstHandle[rt.Option[AST]]](), ver_handle))
		}
		if !include_ast {
			// The AST for this verification job is already being streamed.
			return withoutAst()
		}
		ast_id, ok := ver_handle.Prev_job_id().Unpack()
		if !ok {
			// The AST for this verification job wasn't created by this server.
			return withoutAst()
		}
		// The AST construction job may have been cleaned up
		// (if all of its messages were already consumed)
		ast_handle_fut, ok := self.Ast_jobs().LookupJob(ast_id).Unpack()
		if !ok {
			return withoutAst()
		}
		return jobFutureMap(onExecutor, ast_handle_fut, func(ast_handle *AstHandle[rt.Option[AST]]) handles {
			return rt.T2(rt.Some(ast_handle), ver_handle)
		})
	})
	return rt.Some[UnitFuture](unitFutureFlatMap(onExecutor, both, func(t handles) UnitFuture {
		ast_handle_maybe, ver_handle := t.F1, t.F2
		var ver_source Source[Envelope]
		if verHandleIsEmpty(ver_handle) {
			// There were no messages produced during verification.
			ver_source = SourceEmpty[Envelope]()
		} else {
			ver_source = SourceFromPublisher(ver_handle.Publisher())
		}
		combined_source := ver_source
		if ast_handle, ok := ast_handle_maybe.Unpack(); ok {
			combined_source = ver_source.Prepend(SourceFromPublisher(ast_handle.Publisher()))
		} // Otherwise the AST messages were already consumed.
		resulting_source := combined_source.Map(func(e Envelope) A { return self.Unpack(e) })
		resulting_source.RunWithActorRef(clientActor, core.StatusSuccess, func(e error) any { return core.NewStatusFailure(e) })

		// FIXME This assumes that someone will actually complete the verification job queue.
		// FIXME Could we guarantee that the client won't forget to do this?
		if verHandleIsEmpty(ver_handle) {
			return unitFutureSuccessful()
		}
		return sourceQueueWatchCompletion(ver_handle.Queue())
	}))
}

// StreamMessages2 streams all messages generated by the AST backend to some actor.
//
// Deletes the JobHandle on completion.
func (b *VerificationServerBase[AST, A]) StreamMessages2(jid *AstJobId, clientActor ActorRef) rt.Option[UnitFuture] {
	type sourceAndHandle = rt.Tuple2[Source[Envelope], *AstHandle[rt.Option[AST]]]
	self := b.self()
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}

	onExecutor := self.Executor().Execute
	return self.Ast_jobs().LookupJob(jid).Map(func(ast_handle_fut JobFuture[*AstHandle[rt.Option[AST]]]) UnitFuture {
		pair := jobFutureMap(onExecutor, ast_handle_fut, func(ast_handle *AstHandle[rt.Option[AST]]) sourceAndHandle {
			return rt.T2(SourceFromPublisher(ast_handle.Publisher()), ast_handle)
		})
		return unitFutureFlatMap(onExecutor, pair, func(t sourceAndHandle) UnitFuture {
			ast_handle_maybe, ast_handle := t.F1, t.F2
			ast_source := ast_handle_maybe.Map(func(e Envelope) A { return self.Unpack(e) })
			ast_source.RunWithActorRef(clientActor, core.StatusSuccess, func(e error) any { return core.NewStatusFailure(e) })
			return sourceQueueWatchCompletion(ast_handle.Queue())
		})
	})
}

// InterruptAstConstruction requests the AST construction identified by `jid` to stop, analogously to
// `interruptVerification` (which documents the detailed contract). A verification job waiting
// for this AST construction job observes the cancellation as a failed AST artifact and is
// discarded from the job pool (see `initializeProcess`). Note that, unlike verification jobs,
// AST construction jobs are not discarded when their queue completes; interrupting one does
// not change how it is cleaned up (see `discardAstJob`).
func (b *VerificationServerBase[AST, A]) InterruptAstConstruction(jid *AstJobId) JobFuture[bool] {
	self := b.self()
	return VerificationServer_InterruptJob(self, self.Ast_jobs(), jid, StopAstConstruction)
}

// InterruptVerification requests the verification identified by `jid` to stop, without waiting for its
// teardown: a running verification task is interrupted, and a task that has not started yet is prevented
// from ever starting.
//
// The returned future completes once the job's actor has acknowledged the interrupt (bounded
// by `askTimeout`), which is NOT when the verification's teardown has finished: an interrupted
// task cleans up asynchronously (e.g. stopping backend processes) before it completes its
// message queue. Consumers observe the end of the teardown through the job's message stream
// (see `streamMessages`), which completes only once the interrupted task is done cleaning up.
// The job is discarded from the job pool at that point (see `initializeProcess`); this method
// deliberately does not discard the job early, so that a new job's resources cannot race with
// the interrupted job's teardown.
//
// Returns true iff an active verification task has been interrupted. In particular, false is
// returned if the job id is unknown (e.g. because the job already finished and has been
// cleaned up), the job's task already completed, or this server is not running. Note that a
// verification job that waits for a separate AST construction job (see
// `initializeVerificationProcess`) has no verification task to interrupt yet -- this method
// then returns false and callers should interrupt the AST construction job, which they know
// by id, instead (see `interruptAstConstruction`).
func (b *VerificationServerBase[AST, A]) InterruptVerification(jid *VerJobId) JobFuture[bool] {
	self := b.self()
	return VerificationServer_InterruptJob(self, self.Ver_jobs(), jid, StopVerification)
}

// VerificationServer_InterruptJob asks `jid`'s job actor to interrupt its task; false if there is no such
// active job, the ask is not answered, or the job's handle does not resolve in time.
//
// All future callbacks are deliberately scheduled on the actor system's dispatcher instead of
// on `executor`: the latter is the pool that executes the tasks themselves, i.e. exactly the
// pool that is saturated in the situation this method exists for -- callbacks scheduled there
// would wait in line behind the very tasks they are meant to interrupt. The actor system's
// dispatcher is the right liveness domain because the ask cannot be processed without it
// either. The overall wait is bounded by `askTimeout` because a job's handle future can take
// arbitrarily long to resolve (a verification job's handle only resolves once its prerequisite
// AST construction finished, see `initializeProcess`).
func VerificationServer_InterruptJob[AST, A any, S JobId, T JobHandle](self VerificationServer[AST, A], pool *JobPool[S, T], jid S, msg StopProcessRequest) JobFuture[bool] {
	// Goroutines are the dispatcher: they never wait for a slot of the executor.
	dispatcher := func(callback func()) { go callback() }
	if !self.IsRunning() {
		return jobFutureSuccessful(false)
	}
	handle_future, ok := pool.LookupJob(jid).Unpack()
	if !ok {
		return jobFutureSuccessful(false)
	}
	interruptFuture := jobFutureRecover(dispatcher, jobFutureFlatMap(dispatcher, handle_future, func(handle T) JobFuture[bool] {
		if handle.Job_actor() == nil {
			// the job failed before a task was submitted
			return jobFutureSuccessful(false)
		}
		reply := jobFutureMapTo[*StopProcessReply](handle.Job_actor().(AskActorRef).Ask(msg, self.AskTimeout()))
		return jobFutureMap(dispatcher, reply, (*StopProcessReply).Interrupted)
	}), func(e error) (bool, bool) { return false, isNonFatal(e) })
	// Future.firstCompletedOf(Seq(interruptFuture, timeoutFuture))
	first := core.NewPromise[bool]()
	timer := time.AfterFunc(self.AskTimeout(), func() { first.TryComplete(false, nil) })
	core.FutureOnComplete(dispatcher, interruptFuture, func(v bool, err error) {
		timer.Stop()
		first.TryComplete(v, err)
	})
	return first
}

// Stop stops an instance of VerificationServer from running.
// The actor system and executor do not get terminated and are the responsibility of the caller
//
// As such it should be the last method called. Calling any other function after stop will
// result in an IllegalStateException.
func (b *VerificationServerBase[AST, A]) Stop() JobFuture[[]string] {
	self := b.self()
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}
	self.SetIsRunning(false)
	result := core.NewPromise[[]string]()
	core.FutureOnComplete(self.Executor().Execute, self.GetInterruptFutureList(), func(r []string, err error) {
		_, thrown := rt.Try(func() struct{} {
			self.TermActor_().Tell(Exit)
			if err == nil {
				fmt.Println("shutting down...")
			} else {
				fmt.Println("forcibly shutting down...")
			}
			// delete termActor since we no longer need it. Otherwise, start() cannot be called
			self.SetTermActor_(nil)
			return struct{}{}
		})
		if thrown != nil {
			r, err = nil, thrown
		}
		result.TryComplete(r, err)
	})
	return result
}

// GetInterruptFutureList interrupts active jobs upon termination of the server.
func (b *VerificationServerBase[AST, A]) GetInterruptFutureList() JobFuture[[]string] {
	self := b.self()
	askTimeout := 1000 * time.Millisecond
	onExecutor := self.Executor().Execute
	recoverAskTimeout := func(f JobFuture[string]) JobFuture[string] {
		return jobFutureRecover(onExecutor, f, func(e error) (string, bool) {
			if _, ok := e.(*AskTimeoutException); ok {
				return "Job actor already terminated.", true
			}
			return "", false
		})
	}
	interrupt := func(actor ActorRef, msg StopProcessRequest) JobFuture[string] {
		reply := jobFutureMapTo[*StopProcessReply](actor.(AskActorRef).Ask(msg, askTimeout))
		return jobFutureMap(onExecutor, reply, (*StopProcessReply).Message)
	}
	var interrupt_future_list []JobFuture[string]
	for _, kv := range self.Ver_jobs().JobHandles().Entries() {
		interrupt_future_list = append(interrupt_future_list, recoverAskTimeout(jobFutureFlatMap(onExecutor, kv.F2, func(handle *VerHandle) JobFuture[string] {
			if handle.Job_actor() == nil {
				return jobFutureSuccessful("Job had no actor.")
			}
			return interrupt(handle.Job_actor(), StopVerification)
		})))
	}
	for _, kv := range self.Ast_jobs().JobHandles().Entries() {
		interrupt_future_list = append(interrupt_future_list, recoverAskTimeout(jobFutureFlatMap(onExecutor, kv.F2, func(handle *AstHandle[rt.Option[AST]]) JobFuture[string] {
			return interrupt(handle.Job_actor(), StopAstConstruction)
		})))
	}
	return jobFutureSequence(interrupt_future_list)
}

type DefaultVerificationServerStart[AST, A any] interface {
	VerificationServer[AST, A]
	Is_DefaultVerificationServerStart()
}

// DefaultVerificationServerStart_Start is the override of start mixed in by DefaultVerificationServerStart.
func DefaultVerificationServerStart_Start[AST, A any](self DefaultVerificationServerStart[AST, A], active_jobs int) UnitFuture {
	self.SetAst_jobs(NewJobPool[*AstJobId, *AstHandle[rt.Option[AST]]]("VSI-AST-pool", active_jobs, self.Ast_id_fact()))
	self.SetVer_jobs(NewJobPool[*VerJobId, *VerHandle]("VSI-Verification-pool", active_jobs, self.Ver_id_fact()))
	self.SetTermActor_(self.System().ActorOfNamed(
		TerminatorObj.Props(self.Ast_jobs(), self.Ver_jobs(), rt.None[JobFuture[ServerBinding]](), self.Executor()),
		TerminatorObj.GetNextTerminatorName()))
	self.SetIsRunning(true)
	return unitFutureSuccessful()
}

// --- scala.concurrent.Future operations on JobFuture ---
//
// `run` is the ExecutionContext on which the callback is scheduled.

func jobFutureSuccessful[T any](value T) JobFuture[T] {
	p := core.NewPromise[T]()
	p.TryComplete(value, nil)
	return p
}
func jobFutureFailed[T any](err error) JobFuture[T] {
	p := core.NewPromise[T]()
	var zero T
	p.TryComplete(zero, err)
	return p
}
func jobFutureFlatMap[T, U any](run func(func()), f JobFuture[T], fn func(T) JobFuture[U]) JobFuture[U] {
	p := core.NewPromise[U]()
	core.FutureOnComplete(run, f, func(value T, err error) {
		var zero U
		if err != nil {
			p.TryComplete(zero, err)
			return
		}
		next, thrown := rt.Try(func() JobFuture[U] { return fn(value) })
		if thrown != nil {
			p.TryComplete(zero, thrown)
			return
		}
		p.CompleteWith(next)
	})
	return p
}
func jobFutureMap[T, U any](run func(func()), f JobFuture[T], fn func(T) U) JobFuture[U] {
	return jobFutureFlatMap(run, f, func(value T) JobFuture[U] { return jobFutureSuccessful(fn(value)) })
}
// jobFutureRecover is Future.recover; handler reports false where the partial function is undefined.
func jobFutureRecover[T any](run func(func()), f JobFuture[T], handler func(error) (T, bool)) JobFuture[T] {
	p := core.NewPromise[T]()
	core.FutureOnComplete(run, f, func(value T, err error) {
		if err != nil {
			original := err
			recovered, thrown := rt.Try(func() T {
				v, ok := handler(original)
				if ok {
					err = nil
				}
				return v
			})
			if thrown != nil {
				err = thrown
			}
			value = recovered
		}
		p.TryComplete(value, err)
	})
	return p
}
func jobFutureMapTo[T any](f JobFuture[any]) JobFuture[T] {
	return jobFutureMap(core.OnCallingThread, f, func(value any) T {
		v, ok := value.(T)
		if !ok {
			panic(rt.NewClassCastException(fmt.Sprintf("Cannot cast %T to %T", value, v)))
		}
		return v
	})
}
func jobFutureSequence[T any](fs []JobFuture[T]) JobFuture[[]T] {
	p := core.NewPromise[[]T]()
	go func() {
		values := make([]T, 0, len(fs))
		for _, f := range fs {
			value, err := f.Value()
			if err != nil {
				p.TryComplete(nil, err)
				return
			}
			values = append(values, value)
		}
		p.TryComplete(values, nil)
	}()
	return p
}

func unitFutureSuccessful() UnitFuture {
	u := core.NewUnitPromise()
	u.TryComplete(nil)
	return u
}
func unitFutureFlatMap[T any](run func(func()), f JobFuture[T], fn func(T) UnitFuture) UnitFuture {
	u := core.NewUnitPromise()
	core.FutureOnComplete(run, f, func(value T, err error) {
		if err != nil {
			u.TryComplete(err)
			return
		}
		next, thrown := rt.Try(func() UnitFuture { return fn(value) })
		if thrown != nil {
			u.TryComplete(thrown)
			return
		}
		core.UnitFutureOnComplete(core.OnCallingThread, next, func(failure any) {
			if failure != nil {
				u.TryComplete(rt.AsError(failure))
			} else {
				u.TryComplete(nil)
			}
		})
	})
	return u
}

// --- Akka stream boundaries required by the original server code ---

// WatchableSourceQueue adds SourceQueueWithComplete.watchCompletion to the queue contract.
type WatchableSourceQueue interface {
	SourceQueueWithComplete[Envelope]
	WatchCompletion() UnitFuture
}
func sourceQueueWatchCompletion(queue SourceQueueWithComplete[Envelope]) UnitFuture {
	return queue.(WatchableSourceQueue).WatchCompletion()
}

// Source is the part of akka.stream.scaladsl.Source used by the servers. materialize
// attaches to the upstream publishers; the returned function then emits
// all elements in order and returns the failure of the stream, if any.
type Source[T any] struct{ materialize func() func(emit func(T)) error }

func SourceEmpty[T any]() Source[T] {
	return Source[T]{materialize: func() func(func(T)) error {
		return func(func(T)) error { return nil }
	}}
}
func SourceFromPublisher[T any](publisher Publisher[T]) Source[T] {
	return Source[T]{materialize: func() func(func(T)) error {
		s := &publisherSubscriber[T]{subscribed: make(chan Subscription, 1), next: make(chan T, 1), done: make(chan error, 1)}
		publisher.Subscribe(s)
		return s.drain
	}}
}
// Prepend emits all elements of that before the elements of this source.
func (s Source[T]) Prepend(that Source[T]) Source[T] {
	return Source[T]{materialize: func() func(func(T)) error {
		second, first := s.materialize(), that.materialize()
		return func(emit func(T)) error {
			if err := first(emit); err != nil {
				return err
			}
			return second(emit)
		}
	}}
}
func (s Source[T]) Map[U any](f func(T) U) Source[U] {
	return Source[U]{materialize: func() func(func(U)) error {
		run := s.materialize()
		return func(emit func(U)) error { return run(func(x T) { emit(f(x)) }) }
	}}
}
// Run materializes the source and passes its elements to emit on the calling goroutine.
// A panic in a stage fails the stream.
func (s Source[T]) Run(emit func(T)) error {
	return sourceRun(s.materialize(), emit)
}
func sourceRun[T any](run func(func(T)) error, emit func(T)) error {
	err, thrown := rt.Try(func() error { return run(emit) })
	if thrown != nil {
		return thrown
	}
	return err
}
// RunWithActorRef is runWith(Sink.actorRef(ref, onCompleteMessage, onFailureMessage)).
func (s Source[T]) RunWithActorRef(ref ActorRef, onCompleteMessage any, onFailureMessage func(error) any) {
	run := s.materialize()
	go func() {
		if err := sourceRun(run, func(x T) { ref.Tell(x) }); err != nil {
			ref.Tell(onFailureMessage(err))
		} else {
			ref.Tell(onCompleteMessage)
		}
	}()
}

// publisherSubscriber requests one element at a time, so that the publisher is backpressured.
type publisherSubscriber[T any] struct {
	subscribed chan Subscription
	next chan T
	done chan error
}
func (s *publisherSubscriber[T]) OnSubscribe(subscription Subscription) { s.subscribed <- subscription }
func (s *publisherSubscriber[T]) OnNext(x T) { s.next <- x }
func (s *publisherSubscriber[T]) OnError(err error) { s.done <- err }
func (s *publisherSubscriber[T]) OnComplete() { s.done <- nil }
func (s *publisherSubscriber[T]) drain(emit func(T)) error {
	subscription := <-s.subscribed
	finished := false
	defer func() {
		if !finished {
			subscription.Cancel() // emit panicked
		}
	}()
	for {
		subscription.Request(1)
		select {
		case x := <-s.next:
			emit(x)
		case err := <-s.done:
			// An element delivered before the termination signal precedes it.
			select {
			case x := <-s.next:
				emit(x)
			default:
			}
			finished = true
			return err
		}
	}
}
