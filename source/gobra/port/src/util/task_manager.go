// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/TaskManager.scala, Gobra
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import (
	"fmt"
	"sync"

	"gobra-direct/viper/rt"
)

type TaskManagerMode int

const (
	Lazy TaskManagerMode = iota
	Sequential
	Parallel
)

type Job[I, R any] struct {
	sequentialPrecompute func() I
	compute              func(I) R
	precomputationResult I
	precomputed          bool
	precomputationMu     sync.Mutex
	computationMu        sync.Mutex
	computationStarted   bool
	promise              *Future[R]
}

func NewJob[I, R any](sequentialPrecompute func() I, compute func(I) R) *Job[I, R] {
	return &Job[I, R]{sequentialPrecompute: sequentialPrecompute, compute: compute, promise: NewFuture[R]()}
}
func (j *Job[I, R]) GetFuture() *Future[R] { return j.promise }

func (j *Job[I, R]) TriggerPrecomputation() I {
	j.precomputationMu.Lock()
	defer j.precomputationMu.Unlock()
	if !j.precomputed {
		j.precomputationResult = j.sequentialPrecompute()
		j.precomputed = true
	}
	return j.precomputationResult
}

func (j *Job[I, R]) beginExecution() (R, bool) {
	j.computationMu.Lock()
	defer j.computationMu.Unlock()
	if v, ready := j.GetFuture().Value(); ready {
		if v.Failure == nil {
			return v.Result, true
		}
		Violation(fmt.Sprintf("Job resulted in exception: %v", v.Failure))
	}
	ViolationCondition(!j.computationStarted, func() string { return fmt.Sprintf("Job %p is already on-going", j) })
	j.computationStarted = true
	var zero R
	return zero, false
}

func (j *Job[I, R]) Execute() R {
	if result, computed := j.beginExecution(); computed {
		return result
	}
	defer func() {
		if failure := recover(); failure != nil {
			// TaskManager.scala catches Exception, not Error. These
			// two concrete native Error carriers must leave the Job
			// promise pending and propagate to the original caller.
			switch failure.(type) {
			case *rt.AssertionError, *rt.NotImplementedError:
				panic(failure)
			default:
				j.promise.Complete(FutureValue[R]{Failure: failure})
				panic(failure)
			}
		}
	}()
	res := j.compute(j.TriggerPrecomputation())
	j.promise.Complete(FutureValue[R]{Result: res})
	return res
}

type TaskManager[K comparable, I, R any] struct {
	mode     TaskManagerMode
	executor FutureExecutor
	jobs     sync.Map
    reserveProducerJoin func() func()
}

func NewTaskManager[K comparable, I, R any](mode TaskManagerMode, executor FutureExecutor) *TaskManager[K, I, R] {
	return &TaskManager[K, I, R]{mode: mode, executor: executor}
}

// Opt-in request-local lifetime observation. The source scheduler and job
// promise do not change. The callback is fixed before the first job.
func NewTaskManagerWithProducerJoin[K comparable,I,R any](mode TaskManagerMode,executor FutureExecutor,reserve func()func()) *TaskManager[K,I,R] {
    if reserve==nil { Violation("scoped task producer reservation is absent") }
    return &TaskManager[K,I,R]{mode:mode,executor:executor,reserveProducerJoin:reserve}
}

// Observe an actual synchronous source producer, including panic unwind.
// The join is not a result, attribution scope, or completed source phase.
func runJoinedTaskProducer(reserve func()func(),body func()) {
    if reserve==nil {body();return}
    release:=reserve()
    if release==nil {Violation("scoped task producer reservation is incomplete")}
    defer release()
    body()
}

// Reserve before creating the native continuation waiter, not inside the
// newly created goroutine. Its join spans the actual body's return, including
// panic unwind; a published Future result is not a waiter-exit receipt.
// With no scoped request, launch exactly the ordinary waiter.
func StartJoinedTaskProducer(reserve func()func(),body func()) {
    if reserve==nil {go body();return}
    release:=reserve()
    if release==nil {Violation("scoped task producer reservation is incomplete")}
    go func(){defer release();body()}()
}

// Reserve before the actual executor submission, release after the actual
// callback returns, never when its result promise completes. Preserve
// existing native submission failures. Scala Future.apply can instead
// capture NonFatal rejection in its discarded Future; that source
// rejection boundary remains unresolved. Only the exact default native executor's
// known pre-enqueue rejection can release an unentered producer here;
// unknown executor admission remains unresolved rather than claimed joined.
func SubmitJoinedTaskProducer(executor FutureExecutor,reserve func()func(),body func()) {
    if reserve==nil {executor.Execute(body);return}
    release:=reserve()
    if release==nil {Violation("scoped task producer reservation is incomplete")}
    defer func(){
        if failure:=recover();failure!=nil {
            if _,native:=executor.(*DefaultGobraExecutionContext);native {
                if rejected,ok:=failure.(*rt.Throwable);ok&&rejected!=nil&&rejected.Name=="java.util.concurrent.RejectedExecutionException" {
                    release()
                }
            }
            panic(failure)
        }
    }()
    executor.Execute(func(){ defer release();body() })
}
func (t *TaskManager[K, I, R]) AddIfAbsent(id K, job *Job[I, R]) {
	_, loaded := t.jobs.LoadOrStore(id, job)
	if loaded {
		return
	}
    runJoinedTaskProducer(t.reserveProducerJoin,func(){job.TriggerPrecomputation()})
	 switch t.mode {
	 case Sequential:
         runJoinedTaskProducer(t.reserveProducerJoin,func(){job.Execute()})
	 case Lazy:
	 case Parallel:
         SubmitJoinedTaskProducer(t.executor,t.reserveProducerJoin,func(){runJobFuture(job)})
	 }
}
func runJobFuture[I, R any](j *Job[I, R]) {
	// The Scala Future captures the thrown failure on its own future; the job
	// also records the same failure in its exposed promise.
	defer func() { _ = recover() }()
	j.Execute()
}
func (t *TaskManager[K, I, R]) GetResult(id K) *Future[R] {
	value, present := t.jobs.Load(id)
	ViolationCondition(present && value != nil, func() string { return fmt.Sprintf("Task %v not found", id) })
	job := value.(*Job[I, R])
	if t.mode == Lazy {
        runJoinedTaskProducer(t.reserveProducerJoin,func(){job.Execute()})
	}
	return job.GetFuture()
}
func (t *TaskManager[K, I, R]) GetResultBlocking(id K) R { return t.GetResult(id).Await() }

type keyedResult[K comparable, R any] struct {
	key    K
	result R
}

func (t *TaskManager[K, I, R]) GetAllResultsWithKeys() *Future[map[K]R] {
	// Scala materializes the weakly consistent map traversal before starting
	// any lazy jobs; a job added during computation belongs to a later call.
	type entry struct {
		key K
		job *Job[I, R]
	}
	var jobs []entry
	t.jobs.Range(func(k, v any) bool {
		jobs = append(jobs, entry{key: k.(K), job: v.(*Job[I, R])})
		return true
	})
	futures := make([]*Future[keyedResult[K, R]], 0, len(jobs))
	for _, entry := range jobs {
		key, job := entry.key, entry.job
		if t.mode == Lazy {
            runJoinedTaskProducer(t.reserveProducerJoin,func(){job.Execute()})
		}
		f := MapFutureWithProducerJoin(t.executor, job.GetFuture(), func(result R) keyedResult[K, R] {
			return keyedResult[K, R]{key: key, result: result}
		},t.reserveProducerJoin)
		futures = append(futures, f)
	}
	return sequenceKeyedResultsWithProducerJoin(futures,t.reserveProducerJoin)
}

func sequenceKeyedResults[K comparable,R any](futures []*Future[keyedResult[K,R]]) *Future[map[K]R]{
    return sequenceKeyedResultsWithProducerJoin(futures,nil)
}
func sequenceKeyedResultsWithProducerJoin[K comparable,R any](futures []*Future[keyedResult[K,R]],reserve func()func()) *Future[map[K]R]{
	out := NewFuture[map[K]R]()
	result := make(map[K]R, len(futures))
	if len(futures) == 0 {
		out.Complete(FutureValue[map[K]R]{Result: result})
		return out
	}
	// Future.sequence can propagate a completed failure without waiting for
	// jobs earlier in the map traversal. Never expose a partial result map.
	var mu sync.Mutex
	for _, future := range futures {
        f:=future
        // The existing fail-fast sequence waiter has its own real body
        // lifetime; publishing a failure does not release another job's
        // existing producer or map callback.
        StartJoinedTaskProducer(reserve,func(){
			select {
			case <-out.done:
				return
			case <-f.done:
			}
			if f.value.Failure != nil {
				out.Complete(FutureValue[map[K]R]{Failure: f.value.Failure})
				return
			}
			pair := f.value.Result
			mu.Lock()
			defer mu.Unlock()
			result[pair.key] = pair.result
			if len(result) == len(futures) {
				out.Complete(FutureValue[map[K]R]{Result: result})
			}
        })
	}
	return out
}
