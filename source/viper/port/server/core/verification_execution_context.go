// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/core/VerificationExecutionContext.scala

// Package core is the part of viper.server.core that programs share with ViperServer: the verification execution
// context, with the futures and the actor system it is defined in terms of. It needs no backend and no solver.
package core

import (
	"fmt"
	"runtime"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

type VerificationExecutionContext interface {
	Is_VerificationExecutionContext()
	Execute(runnable func())
	ReportFailure(cause error)
	ExecutorService() ExecutorService
	ActorSystem() ActorSystem
	Submit(r func()) RunnableFuture
	// Terminate terminates the executor and actor system.
	Terminate(timeoutMSec int64)
	// Restart restarts the actor system.
	Restart() UnitFuture
}

type DefaultVerificationExecutionContextObjT struct{ minNumberOfThreads int }

var DefaultVerificationExecutionContextObj = &DefaultVerificationExecutionContextObjT{
	// at least 3 threads seem to be needed if the actor system is also using the same thread pool. Otherwise, if the actor
	// system is started using its own (default) executor, a different number of thread might be sufficient.
	// actor system with the default executor like `ActorSystem(actorSystemName)`)
	minNumberOfThreads: 3,
}

// MinNumberOfThreads is the minimum number of threads needed for the thread pool in the DefaultVerificationExecutionContext.
func (o *DefaultVerificationExecutionContextObjT) MinNumberOfThreads() int {
	return o.minNumberOfThreads
}

// DefaultVerificationExecutionContext provides a default verification execution context based on a fixed thread pool.
// The actor system is not using that thread pool but is using akka's default executor. (There have been issues starting
// the (default) akka logger in the unit tests because of some blocking behavior of the thread pool when sharing the same
// thread pool.)
// The thread pool uses as many threads as there are processors available (but at least 2). Each started thread
// gets a stack of 128MB.
// The purpose of a verification execution context is that it can be passed to ViperServer and ViperServer will
// use the provided verification execution context whenever an actor or any task requiring a separate thread is
// executed.
type DefaultVerificationExecutionContext struct {
    sourceSelf *DefaultVerificationExecutionContext
	actorSystemName  string
	threadNamePrefix string
	threadPoolSize   rt.Option[int]
	nThreads         rt.Lazy[int]
	threadStackSize  rt.Lazy[int64]
	service          rt.Lazy[ExecutorService]
	context          rt.Lazy[ExecutorService]
	system           rt.Option[ActorSystem]
}

// NewDefaultVerificationExecutionContext has the original defaults "Actor_System", "thread" and None.
func NewDefaultVerificationExecutionContext(actorSystemName string, threadNamePrefix string, threadPoolSize rt.Option[int]) *DefaultVerificationExecutionContext {
	c := &DefaultVerificationExecutionContext{
		actorSystemName: actorSystemName, threadNamePrefix: threadNamePrefix, threadPoolSize: threadPoolSize,
	}
	c.system = rt.Some[ActorSystem](newNativeActorSystem(actorSystemName))
    c.sourceSelf=c
	return c
}

// Actual constructed native default context, not a zero or copied
// struct. Reading this witness does not demand any lazy executor,
// actor state, thread pool or termination.
func(c *DefaultVerificationExecutionContext) ScopedSourceNativeOwnerBound()bool{
    return c!=nil&&c.sourceSelf==c
}

// GobraRunner.main original new DefaultGobraExecutionContext() uses
// the three default constructor arguments. This source-specific
// Main check leaves all ordinary/custom contexts untouched.
func(c *DefaultVerificationExecutionContext) ScopedSourceDefaultMainOwnerBound()bool{
    return c.ScopedSourceNativeOwnerBound()&&c.actorSystemName=="Actor_System"&&
        c.threadNamePrefix=="thread"&&c.threadPoolSize.IsEmpty()
}

func (*DefaultVerificationExecutionContext) Is_VerificationExecutionContext() {}

func (c *DefaultVerificationExecutionContext) NThreads() int {
	return c.nThreads.Get(func() int {
		return c.threadPoolSize.GetOrElse(func() int {
			return max(DefaultVerificationExecutionContextObj.MinNumberOfThreads(), runtime.NumCPU())
		})
	})
}
func (c *DefaultVerificationExecutionContext) ThreadStackSize() int64 {
	return c.threadStackSize.Get(func() int64 {
		return 128 * 1024 * 1024 // 128M seems to consistently be recommended by Silicon and Carbon
	})
}

func (c *DefaultVerificationExecutionContext) ExecutorService() ExecutorService {
	return c.service.Get(func() ExecutorService {
		var mCount atomic.Int32
		mCount.Store(1)
		return newNativeFixedThreadPool(c.NThreads(), func(runnable func()) func() {
			threadName := fmt.Sprintf("%s-%d", c.threadNamePrefix, mCount.Add(1)-1)
			return nativeThread(threadName, runnable, c.ThreadStackSize())
		})
	})
}

// getContext is ExecutionContext.fromExecutorService(executorService), which only delegates.
func (c *DefaultVerificationExecutionContext) getContext() ExecutorService {
	return c.context.Get(c.ExecutorService)
}

func (c *DefaultVerificationExecutionContext) Execute(runnable func()) {
	c.getContext().Execute(runnable)
}

func (c *DefaultVerificationExecutionContext) ReportFailure(cause error) {
	c.getContext().ReportFailure(cause)
}

func (c *DefaultVerificationExecutionContext) ActorSystem() ActorSystem {
	if s, ok := c.system.Unpack(); ok {
		return s
	}
	panic(rt.NewIllegalStateException("actor system has been terminated"))
}

func (c *DefaultVerificationExecutionContext) Submit(r func()) RunnableFuture {
	return c.getContext().Submit(r)
}

// Terminate terminates executor and actor system. The original default of timeoutMSec is 1000.
func (c *DefaultVerificationExecutionContext) Terminate(timeoutMSec int64) {
	oldSystem := c.ActorSystem()
	c.system = rt.None[ActorSystem]()
	awaitReady(oldSystem.Terminate(), timeoutMSec)
	c.ExecutorService().Shutdown()
	c.ExecutorService().AwaitTermination(timeoutMSec)
}

// Restart restarts the actor system.
func (c *DefaultVerificationExecutionContext) Restart() UnitFuture {
	// the executor service stays untouched, i.e. only the actor system is restarted
	oldSystem := c.ActorSystem()
	c.system = rt.None[ActorSystem]()
	result := NewUnitPromise()
	UnitFutureOnComplete(c.Execute, oldSystem.Terminate(), func(failure any) {
		if failure != nil {
			result.TryComplete(rt.AsError(failure))
			return
		}
		_, thrown := rt.Try(func() struct{} {
			// set new actor system:
			c.system = rt.Some[ActorSystem](newNativeActorSystem(c.actorSystemName))
			return struct{}{}
		})
		result.TryComplete(thrown)
	})
	return result
}
