// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/JobPool.scala

package server

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

type JobId interface {
	Is_JobId()
	Id() int
	Tag() string
	String() string
}

type AstJobId struct{ id int }
func NewAstJobId(id int) *AstJobId { return &AstJobId{id: id} }
func (*AstJobId) Is_JobId() {}
func (a *AstJobId) Id() int { return a.id }
func (*AstJobId) Tag() string { return "ast" }
func (a *AstJobId) String() string { return fmt.Sprintf("%s_id_%d", a.Tag(), a.Id()) }
func (*AstJobId) ProductPrefix() string { return "AstJobId" }
func (a *AstJobId) ProductElements() []any { return []any{a.id} }

type VerJobId struct{ id int }
func NewVerJobId(id int) *VerJobId { return &VerJobId{id: id} }
func (*VerJobId) Is_JobId() {}
func (v *VerJobId) Id() int { return v.id }
func (*VerJobId) Tag() string { return "ver" }
func (v *VerJobId) String() string { return fmt.Sprintf("%s_id_%d", v.Tag(), v.Id()) }
func (*VerJobId) ProductPrefix() string { return "VerJobId" }
func (v *VerJobId) ProductElements() []any { return []any{v.id} }

type JobHandle interface {
	Is_JobHandle()
	Tag() string // identify the kind of job this is
	Job_actor() ActorRef
	Queue() SourceQueueWithComplete[Envelope]
	Publisher() Publisher[Envelope]
}

type AstHandle[R any] struct {
	jobActor ActorRef
	queue SourceQueueWithComplete[Envelope]
	publisher Publisher[Envelope]
	artifact JobFuture[R]
}
func NewAstHandle[R any](actor ActorRef, queue SourceQueueWithComplete[Envelope], publisher Publisher[Envelope], artifact JobFuture[R]) *AstHandle[R] {
	return &AstHandle[R]{actor, queue, publisher, artifact}
}
func (*AstHandle[R]) Is_JobHandle() {}
func (*AstHandle[R]) Tag() string { return "AST" }
func (a *AstHandle[R]) Job_actor() ActorRef { return a.jobActor }
func (a *AstHandle[R]) Queue() SourceQueueWithComplete[Envelope] { return a.queue }
func (a *AstHandle[R]) Publisher() Publisher[Envelope] { return a.publisher }
func (a *AstHandle[R]) Artifact() JobFuture[R] { return a.artifact }
func (*AstHandle[R]) ProductPrefix() string { return "AstHandle" }
func (a *AstHandle[R]) ProductElements() []any { return []any{a.jobActor,a.queue,a.publisher,a.artifact} }

type VerHandle struct {
	jobActor ActorRef
	queue SourceQueueWithComplete[Envelope]
	publisher Publisher[Envelope]
	prevJobID rt.Option[*AstJobId]
}
func NewVerHandle(actor ActorRef, queue SourceQueueWithComplete[Envelope], publisher Publisher[Envelope], prevJobID rt.Option[*AstJobId]) *VerHandle {
	return &VerHandle{actor, queue, publisher, prevJobID}
}
func (*VerHandle) Is_JobHandle() {}
func (*VerHandle) Tag() string { return "VER" }
func (v *VerHandle) Job_actor() ActorRef { return v.jobActor }
func (v *VerHandle) Queue() SourceQueueWithComplete[Envelope] { return v.queue }
func (v *VerHandle) Publisher() Publisher[Envelope] { return v.publisher }
func (v *VerHandle) Prev_job_id() rt.Option[*AstJobId] { return v.prevJobID }
func (*VerHandle) ProductPrefix() string { return "VerHandle" }
func (v *VerHandle) ProductElements() []any { return []any{v.jobActor,v.queue,v.publisher,v.prevJobID} }

type JobPool[S JobId,T JobHandle] struct {
	tag string
	maxActiveJobs int
	jidFact func(int) S
	jobHandles_ *rt.MutMap[S,*core.Promise[T]]
	jobExecutors_ *rt.MutMap[S,func() JobFuture[T]]
	jobCache_ *rt.MutMap[S,JobFuture[T]]
	nextJobId_ atomic.Int32
}
func NewJobPool[S JobId,T JobHandle](tag string, maxActiveJobs int, jidFact func(int) S) *JobPool[S,T] {
	return &JobPool[S,T]{
		tag:tag, maxActiveJobs:maxActiveJobs, jidFact:jidFact,
		jobHandles_:rt.NewMutMap[S,*core.Promise[T]](),
		jobExecutors_:rt.NewMutMap[S,func() JobFuture[T]](),
		jobCache_:rt.NewMutMap[S,JobFuture[T]](),
	}
}
// NewJobPoolDefault supplies the original default MAX_ACTIVE_JOBS = 3.
func NewJobPoolDefault[S JobId,T JobHandle](tag string,jidFact func(int)S)*JobPool[S,T]{
 return NewJobPool[S,T](tag,3,jidFact)
}
func (p *JobPool[S,T]) Tag() string { return p.tag }
func (p *JobPool[S,T]) MAX_ACTIVE_JOBS() int { return p.maxActiveJobs }
func (p *JobPool[S,T]) Jid_fact() func(int) S { return p.jidFact }
func (p *JobPool[S,T]) JobHandles() rt.Map[S,JobFuture[T]] {
	m := rt.NewMutMap[S,JobFuture[T]]()
	for _, kv := range p.jobHandles_.Entries() { m.Put(kv.F1, kv.F2) }
	return m.ToMap()
}
func (p *JobPool[S,T]) NewJobsAllowed() bool { return len(p.JobHandles().Entries()) < p.MAX_ACTIVE_JOBS() }
func (p *JobPool[S,T]) BookNewJob(jobExecutor func(S) JobFuture[T]) S {
	rt.Require(p.NewJobsAllowed(), nil)
	newJID := p.Jid_fact()(int(p.nextJobId_.Add(1)-1))
	p.jobHandles_.Put(newJID, core.NewPromise[T]())
	p.jobExecutors_.Put(newJID, func() JobFuture[T] {
		if p.jobCache_.Contains(newJID) {
			// This prevents recomputing the same future multiple times.
			return p.jobCache_.Apply(newJID)
		}
		// Create Future[JobHandle].
		tFuture := jobExecutor(newJID)
		// Cache the newly created Future[JobHandle] for later reference.
		p.jobCache_.Put(newJID, tFuture)
		return tFuture
	})
	return newJID
}

// Removes the job from this pool, freeing its slot. This is deliberately not accessible
// outside the vsi layer: discarding at the wrong moment violates the job lifecycle's
// invariants (e.g. a job discarded before its message stream is attached can never be
// streamed, and an eagerly freed slot admits a new job that will contend with the old job
// about resources). Frontends express such policies through `VerificationServer`'s dedicated
// methods instead.
func (p *JobPool[S,T]) discardJob(jid S) {
	p.jobHandles_.Remove(jid)
	p.jobExecutors_.Remove(jid)
	p.jobCache_.Remove(jid)
}
func (p *JobPool[S,T]) LookupJob(jid S) rt.Option[JobFuture[T]] {
	promise, ok := p.jobHandles_.Get(jid).Unpack()
	if !ok { return rt.None[JobFuture[T]]() }
	// 1. Execute the job and get the result's future OR get the priorly cached result's future.
	// 2. Complete the promise with this future.
	promise.CompleteWith(p.jobExecutors_.Apply(jid)())
	return rt.Some[JobFuture[T]](promise)
}

// JobFuture is the Go boundary for the Scala future used by the VSI artifacts.
// It is the future type of deps/lsp4j, so that the LSP receiver implements the lsp4j service interfaces with it.
type JobFuture[T any] = lsp4j.CompletableFuture[T]
