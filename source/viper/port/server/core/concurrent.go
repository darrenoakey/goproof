// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: deps java.util.concurrent, scala.concurrent (library boundary, not a Viper source file)

package core

import (
	"context"
	"fmt"
	"math"
	"os"
	"runtime/pprof"
	"sync"
	"time"

	"gobra-direct/viper/rt"
)

// --- scala.concurrent boundary: Promise and Future ---
//
// `run` is the ExecutionContext on which a callback is scheduled.

// Promise is a scala.concurrent.Promise and its future.
type Promise[T any] struct {
	done  chan struct{}
	once  sync.Once
	value T
	err   error
}

func NewPromise[T any]() *Promise[T]        { return &Promise[T]{done: make(chan struct{})} }
func (p *Promise[T]) Done() <-chan struct{} { return p.done }
func (p *Promise[T]) Value() (T, error)     { <-p.done; return p.value, p.err }
func (p *Promise[T]) CompleteWith(other rt.Future[T]) {
	if other == p {
		return
	}
	complete := func() { p.once.Do(func() { p.value, p.err = other.Value(); close(p.done) }) }
	select {
	case <-p.done:
		return
	case <-other.Done():
		complete()
	default:
		go func() { <-other.Done(); complete() }()
	}
}

// OnCallingThread is the ExecutionContext that runs a callback immediately.
func OnCallingThread(callback func()) { callback() }

func (p *Promise[T]) TryComplete(value T, err error) bool {
	completed := false
	p.once.Do(func() {
		p.value, p.err = value, err
		close(p.done)
		completed = true
	})
	return completed
}
func failedFuture[T any](err error) rt.Future[T] {
	p := NewPromise[T]()
	var zero T
	p.TryComplete(zero, err)
	return p
}

// FutureOnComplete is Future.onComplete.
func FutureOnComplete[T any](run func(func()), f rt.Future[T], callback func(T, error)) {
	go func() {
		<-f.Done()
		run(func() { callback(f.Value()) })
	}()
}

// UnitFuture is a Future[Done] or Future[Unit]; Failure waits for it and is nil on success.
type UnitFuture interface {
	Done() <-chan struct{}
	Failure() any
}

// UnitPromise is a Promise[Done].
type UnitPromise struct{ promise *Promise[struct{}] }

func NewUnitPromise() *UnitPromise           { return &UnitPromise{promise: NewPromise[struct{}]()} }
func (u *UnitPromise) Done() <-chan struct{} { return u.promise.Done() }
func (u *UnitPromise) Failure() any {
	if _, err := u.promise.Value(); err != nil {
		return err
	}
	return nil
}
func (u *UnitPromise) TryComplete(err error) bool { return u.promise.TryComplete(struct{}{}, err) }

// UnitFutureOnComplete passes the failure, or nil on success, to callback.
func UnitFutureOnComplete(run func(func()), f UnitFuture, callback func(any)) {
	go func() {
		<-f.Done()
		run(func() { callback(f.Failure()) })
	}()
}

// --- java.util.concurrent boundary ---

// RunnableFuture is java.util.concurrent.Future[_].
type RunnableFuture interface {
	Done() <-chan struct{}
	Cancel(mayInterruptIfRunning bool) bool
	Value() any
}

// ExecutorService is java.util.concurrent.ExecutorService with ExecutionContext.reportFailure.
type ExecutorService interface {
	Execute(runnable func())
	ReportFailure(cause error)
	Submit(runnable func()) RunnableFuture
	Shutdown()
	AwaitTermination(timeoutMSec int64) bool
}

// FutureTask is java.util.concurrent.FutureTask.
type FutureTask[T any] interface {
	rt.Future[T]
	IsCancelled() bool
	IsDone() bool
	Cancel(mayInterruptIfRunning bool) bool
	Run()
}

type CancellationException struct{}

// Error is Throwable.toString for the exception without a message.
func (CancellationException) Error() string { return "java.util.concurrent.CancellationException" }

func newJavaThrowable(name, msg string) *rt.Throwable {
	t := rt.NewThrowable(name, msg)
	return &t
}

// nativeMilliseconds converts like TimeUnit.toNanos, i.e. saturating.
func nativeMilliseconds(ms int64) time.Duration {
	const limit = math.MaxInt64 / int64(time.Millisecond)
	if ms > limit {
		return math.MaxInt64
	}
	if ms < -limit {
		return math.MinInt64
	}
	return time.Duration(ms) * time.Millisecond
}

// awaitReady is Await.ready(f, FiniteDuration(timeoutMSec, MILLISECONDS)). It does not inspect the outcome of f.
func awaitReady(f UnitFuture, timeoutMSec int64) {
	if !awaitDone(f.Done(), timeoutMSec) {
		panic(newJavaThrowable("java.util.concurrent.TimeoutException", fmt.Sprintf("Future timed out after [%d milliseconds]", timeoutMSec)))
	}
}
func awaitDone(done <-chan struct{}, timeoutMSec int64) bool {
	select {
	case <-done:
		return true
	default:
	}
	timer := time.NewTimer(nativeMilliseconds(timeoutMSec))
	defer timer.Stop()
	select {
	case <-done:
		return true
	case <-timer.C:
		return false
	}
}

// nativeThread is new Thread(null, runnable, name, stackSize). The name becomes a goroutine label.
// The stack size is only a hint in Java too; goroutine stacks grow on demand beyond 128MB.
func nativeThread(name string, runnable func(), _ int64) func() {
	return func() {
		pprof.SetGoroutineLabels(pprof.WithLabels(context.Background(), pprof.Labels("thread", name)))
		runnable()
	}
}

// nativeFixedThreadPool is Executors.newFixedThreadPool: workers are started on demand up to size,
// further tasks wait in an unbounded queue.
type nativeFixedThreadPool struct {
	mu            sync.Mutex
	ready         *sync.Cond
	queue         []func()
	size          int
	workers       int
	threadFactory func(func()) func()
	shutdown      bool
	terminated    chan struct{}
}

func newNativeFixedThreadPool(size int, threadFactory func(func()) func()) *nativeFixedThreadPool {
	if size <= 0 {
		panic(rt.NewIllegalArgumentException(""))
	}
	p := &nativeFixedThreadPool{size: size, threadFactory: threadFactory, terminated: make(chan struct{})}
	p.ready = sync.NewCond(&p.mu)
	return p
}

func (p *nativeFixedThreadPool) worker(first func()) {
	p.runTask(first)
	for {
		p.mu.Lock()
		for len(p.queue) == 0 && !p.shutdown {
			p.ready.Wait()
		}
		if len(p.queue) == 0 {
			p.workers--
			if p.workers == 0 {
				close(p.terminated)
			}
			p.mu.Unlock()
			return
		}
		task := p.queue[0]
		p.queue[0] = nil
		p.queue = p.queue[1:]
		p.mu.Unlock()
		p.runTask(task)
	}
}

// runTask reports an exception escaping a task. Java replaces the thread in that case; the worker just goes on here.
func (p *nativeFixedThreadPool) runTask(task func()) {
	defer func() {
		if cause := recover(); cause != nil {
			p.ReportFailure(rt.AsError(cause))
		}
	}()
	task()
}

func (p *nativeFixedThreadPool) Execute(runnable func()) {
	if runnable == nil {
		panic(newJavaThrowable("java.lang.NullPointerException", ""))
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.shutdown {
		panic(newJavaThrowable("java.util.concurrent.RejectedExecutionException", "executor has been shut down"))
	}
	if p.workers < p.size {
		thread := p.threadFactory(func() { p.worker(runnable) })
		p.workers++
		go thread()
		return
	}
	p.queue = append(p.queue, runnable)
	p.ready.Signal()
}

// ReportFailure is ExecutionContext.defaultReporter.
func (*nativeFixedThreadPool) ReportFailure(cause error) { rt.PrintStackTrace(os.Stderr, cause) }

func (p *nativeFixedThreadPool) Submit(runnable func()) RunnableFuture {
	if runnable == nil {
		panic(newJavaThrowable("java.lang.NullPointerException", ""))
	}
	task := NewFutureTask(func() any { runnable(); return nil }, nil)
	p.Execute(task.Run)
	return nativeRunnableFuture{task}
}

func (p *nativeFixedThreadPool) Shutdown() {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.shutdown {
		return
	}
	p.shutdown = true
	if p.workers == 0 {
		close(p.terminated)
	}
	p.ready.Broadcast()
}

func (p *nativeFixedThreadPool) AwaitTermination(timeoutMSec int64) bool {
	return awaitDone(p.terminated, timeoutMSec)
}

type nativeRunnableFuture struct{ FutureTask[any] }

// Value is Future.get.
func (f nativeRunnableFuture) Value() any {
	result, err := f.FutureTask.Value()
	if err != nil {
		panic(err)
	}
	return result
}

type nativeFutureTaskState uint8

const (
	nativeTaskNew nativeFutureTaskState = iota
	nativeTaskSuccess
	nativeTaskFailed
	nativeTaskCancelled
)

// nativeFutureTask is java.util.concurrent.FutureTask; finished is its done() hook.
// Cancel(true) sets the interrupt state of the running task, which blocking code observes cooperatively.
type nativeFutureTask[T any] struct {
	mu        sync.Mutex
	callable  func() T
	finished  func()
	done      chan struct{}
	state     nativeFutureTaskState
	running   bool
	interrupt *VerificationInterrupt
	value     T
	failure   error
}

func NewFutureTask[T any](callable func() T, finished func()) FutureTask[T] {
	return &nativeFutureTask[T]{callable: callable, finished: finished, done: make(chan struct{}), interrupt: NewVerificationInterrupt()}
}
func (t *nativeFutureTask[T]) InterruptState() *VerificationInterrupt { return t.interrupt }
func (t *nativeFutureTask[T]) Done() <-chan struct{}                  { return t.done }
func (t *nativeFutureTask[T]) IsCancelled() bool {
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.state == nativeTaskCancelled
}
func (t *nativeFutureTask[T]) IsDone() bool {
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.state != nativeTaskNew
}

// Value is FutureTask.get: a failure of the callable is the cause of an ExecutionException.
func (t *nativeFutureTask[T]) Value() (T, error) {
	<-t.done
	var zero T
	switch t.state {
	case nativeTaskSuccess:
		return t.value, nil
	case nativeTaskCancelled:
		return zero, CancellationException{}
	default:
		e := newJavaThrowable("java.util.concurrent.ExecutionException", rt.Str(t.failure))
		e.Cause = t.failure
		return zero, e
	}
}

// complete makes the outcome visible to waiters before it invokes the done() hook.
func (t *nativeFutureTask[T]) complete(state nativeFutureTaskState, value T, failure error) bool {
	t.mu.Lock()
	if t.state != nativeTaskNew {
		t.mu.Unlock()
		return false
	}
	t.state, t.value, t.failure = state, value, failure
	close(t.done)
	t.mu.Unlock()
	if t.finished != nil {
		t.finished()
	}
	return true
}
func (t *nativeFutureTask[T]) Cancel(mayInterruptIfRunning bool) bool {
	t.mu.Lock()
	interrupt := mayInterruptIfRunning && t.state == nativeTaskNew && t.running
	if interrupt {
		t.interrupt.Interrupt()
	}
	t.mu.Unlock()
	var zero T
	return t.complete(nativeTaskCancelled, zero, nil)
}
func (t *nativeFutureTask[T]) Run() {
	t.mu.Lock()
	if t.state != nativeTaskNew || t.running {
		t.mu.Unlock()
		return
	}
	t.running = true
	t.mu.Unlock()
	value, failure := rt.Try(t.callable)
	t.mu.Lock()
	t.running = false
	t.mu.Unlock()
	if failure != nil {
		t.complete(nativeTaskFailed, value, failure)
	} else {
		t.complete(nativeTaskSuccess, value, nil)
	}
}

// Task-local Java-style interruption state. Blocking native edges that
// consume an interrupt clear it as Java InterruptedException does. Actual
// replayed verifier/prover code must honor the same token at its blocking
// edges; the Go runtime cannot arbitrarily interrupt another goroutine.
type VerificationInterrupt struct {
	mu      sync.Mutex
	pending bool
	done    chan struct{}
}

func NewVerificationInterrupt() *VerificationInterrupt {
	return &VerificationInterrupt{done: make(chan struct{})}
}
func (t *VerificationInterrupt) Done() <-chan struct{} {
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.done
}
func (t *VerificationInterrupt) Interrupt() {
	t.mu.Lock()
	defer t.mu.Unlock()
	if !t.pending {
		t.pending = true
		close(t.done)
	}
}
func (t *VerificationInterrupt) Interrupted() bool {
	t.mu.Lock()
	defer t.mu.Unlock()
	pending := t.pending
	if pending {
		t.pending = false
		t.done = make(chan struct{})
	}
	return pending
}
func TaskInterruptState[T any](future FutureTask[T]) *VerificationInterrupt {
	if task, ok := future.(interface{ InterruptState() *VerificationInterrupt }); ok {
		return task.InterruptState()
	}
	return nil
}
func InterruptibleValue[T any](future rt.Future[T], thread *VerificationInterrupt) (T, error) {
	if thread == nil {
		return future.Value()
	}
	select {
	case <-future.Done():
		return future.Value()
	default:
	}
	select {
	case <-future.Done():
		return future.Value()
	case <-thread.Done():
		thread.Interrupted()
		var zero T
		return zero, context.Canceled
	}
}
