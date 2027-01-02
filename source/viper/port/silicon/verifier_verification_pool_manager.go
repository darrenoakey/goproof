// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/verifier/VerificationPoolManager.scala

package silicon

import (
	"bytes"
	"context"
	"os"
	"runtime"
	"slices"
	"strconv"
	"sync"
	"time"

	"gobra-direct/viper/deps/pool"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// VerificationPoolManager is abstract class VerificationPoolManager(mainVerifier: MainVerifier) extends StatefulComponent.
//
// The abstract type `Worker >: Null <: WorkerVerifier` is replaced by its upper bound WorkerVerifier. Subclasses with more
// specific workers cast where they use the capabilities of these workers.
type VerificationPoolManager interface {
	silver.StatefulComponent
	Is_VerificationPoolManager()

	CreateWorker() WorkerVerifier

	WorkerVerifiers() []WorkerVerifier
	SetWorkerVerifiers(v []WorkerVerifier)
	ThreadPool() *forkJoinPool
	SetThreadPool(v *forkJoinPool)
	WorkerVerifierPool() pool.ObjectPool[WorkerVerifier]
	SetWorkerVerifierPool(v pool.ObjectPool[WorkerVerifier])

	PooledVerifiers() DefaultPooledVerifiers
	PooledVerifiers_() *_pooledVerifiersT

	QueueVerificationTask(task func(WorkerVerifier) []VerificationResult) concurrencyFuture[[]VerificationResult]
}

// VerificationPoolManagerBase holds the state and behaviour of class VerificationPoolManager.
type VerificationPoolManagerBase struct {
 sourcePool *sourceVerificationPoolOwner
	rt.SelfHolder
	mainVerifier MainVerifier

	numberOfWorkers int

	/*private*/
	workerVerifiers []WorkerVerifier // nil until setupWorkerPool, like the Scala var
	/*private*/
	threadPool *forkJoinPool
	/*private*/
	workerVerifierPool pool.ObjectPool[WorkerVerifier]
    scopedTerminal *scopedNativeSiliconTerminal

	// Nested Scala objects, which are initialised on first use
	pooledVerifiers_                    rt.Lazy[*_pooledVerifiersT]
	workerVerifierPoolableObjectFactory rt.Lazy[*WorkerVerifierPoolableObjectFactoryT]
}

// InitVerificationPoolManager is the constructor body. InitSelf has to be called before.
func (b *VerificationPoolManagerBase) InitVerificationPoolManager(mainVerifier MainVerifier) { b.requireOrdinarySourcePool();
	b.mainVerifier = mainVerifier
	b.numberOfWorkers = VerifierObj.Config().NumberOfParallelVerifiers().Apply()
}

func (*VerificationPoolManagerBase) Is_VerificationPoolManager() {}

func (b *VerificationPoolManagerBase) WorkerVerifiers() []WorkerVerifier     { b.requireOrdinarySourcePool(); return b.workerVerifiers }
func (b *VerificationPoolManagerBase) SetWorkerVerifiers(v []WorkerVerifier) { b.requireOrdinarySourcePool(); b.workerVerifiers = v }
func (b *VerificationPoolManagerBase) ThreadPool() *forkJoinPool             { b.requireOrdinarySourcePool(); return b.threadPool }
func (b *VerificationPoolManagerBase) SetThreadPool(v *forkJoinPool)         { b.requireOrdinarySourcePool(); b.threadPool = v }
func (b *VerificationPoolManagerBase) WorkerVerifierPool() pool.ObjectPool[WorkerVerifier] { b.requireOrdinarySourcePool();
	return b.workerVerifierPool
}
func (b *VerificationPoolManagerBase) SetWorkerVerifierPool(v pool.ObjectPool[WorkerVerifier]) { b.requireOrdinarySourcePool();
	b.workerVerifierPool = v
}

// foreachWorker is `workerVerifiers foreach (...)`, which fails if the pool has not been set up yet.
func (b *VerificationPoolManagerBase) foreachWorker(f func(WorkerVerifier)) { b.requireOrdinarySourcePool();
	if b.workerVerifiers == nil {
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.NullPointerException", "workerVerifiers is null")})
	}
	for _, worker := range b.workerVerifiers {
		f(worker)
	}
}

func (b *VerificationPoolManagerBase) PooledVerifiers() DefaultPooledVerifiers { if b.sourcePool!=nil{return b.PooledVerifiers_()};b.requireOrdinarySourcePool();
	return b.PooledVerifiers_()
}

// PooledVerifiers_ is the nested object _pooledVerifiers.
func (b *VerificationPoolManagerBase) PooledVerifiers_() *_pooledVerifiersT { if b.sourcePool!=nil{x,k:=sourcePoolPooledVerifiersModule(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected PooledVerifiers module held"})};return x};b.requireOrdinarySourcePool();
	return b.pooledVerifiers_.Get(func() *_pooledVerifiersT {
		x := &_pooledVerifiersT{}
		x.InitSelf(x)
		x.InitDefaultPooledVerifiers(b)
		return x
	})
}

// _pooledVerifiersT is the object _pooledVerifiers extends DefaultPooledVerifiers; there is one instance per pool manager.
type _pooledVerifiersT struct {
	DefaultPooledVerifiersBase
}

// DefaultPooledVerifiers is trait DefaultPooledVerifiers extends ProverLike, which is nested in VerificationPoolManager.
type DefaultPooledVerifiers interface {
	ProverLike
	Is_DefaultPooledVerifiers()
}

// DefaultPooledVerifiersBase holds the concrete members of the trait DefaultPooledVerifiers.
type DefaultPooledVerifiersBase struct {
 sourceAggregate *sourceAggregateOwner
	ProverLikeBase
	poolManager *VerificationPoolManagerBase // the enclosing instance
}

func (p *DefaultPooledVerifiersBase) InitDefaultPooledVerifiers(poolManager *VerificationPoolManagerBase) {
 if p.sourceAggregate!=nil||poolManager.sourcePool!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected pool native PooledVerifiers ctor held"})}
	p.poolManager = poolManager
	p.ProverLikeInit()
}

func (*DefaultPooledVerifiersBase) Is_DefaultPooledVerifiers() {}

func (p *DefaultPooledVerifiersBase) Emit(content string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateEmit(p.sourceAggregate,content){sourceAggregateUnavailable()};return}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Emit(content) })
}

func (p *DefaultPooledVerifiersBase) Emit2(contents []string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Emit2(contents) })
}

func (p *DefaultPooledVerifiersBase) Assume(term Term) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateAssume(p.sourceAggregate,term){sourceAggregateUnavailable()};return}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Assume(term) })
}

func (p *DefaultPooledVerifiersBase) AssumeAxioms(terms *InsertionOrderedSet[Term], description string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().AssumeAxioms(terms, description) })
}

func (p *DefaultPooledVerifiersBase) Declare(decl Decl) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateDeclare(p.sourceAggregate,decl){sourceAggregateUnavailable()};return}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Declare(decl) })
}

func (p *DefaultPooledVerifiersBase) Comment(content func() string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if content==nil||!sourceAggregateComment(p.sourceAggregate,func()(string,bool){return content(),true}){sourceAggregateUnavailable()};return}
	var lazyC rt.Lazy[string]
	c := func() string { return lazyC.Get(content) }
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Comment(c) })
}

func (p *DefaultPooledVerifiersBase) Saturate2(data rt.Option[*ProverStateSaturationTimeout]) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Saturate2(data) })
}

func (p *DefaultPooledVerifiersBase) Saturate(timeout int, comment string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if int(int32(timeout))!=timeout||!sourceAggregateSaturateDirect(p.sourceAggregate,int32(timeout),comment){sourceAggregateUnavailable()};return}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().Saturate(timeout, comment) })
}

func (p *DefaultPooledVerifiersBase) EmitSettings(contents []string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.poolManager.foreachWorker(func(w WorkerVerifier) { w.Decider().Prover().EmitSettings(contents) })
}

func (p *DefaultPooledVerifiersBase) SetOption(name string, value string) string {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};old,k:=sourceAggregateSetOption(p.sourceAggregate,name,value);if !k{sourceAggregateUnavailable()};return old.text}
	previous := []string{}
	p.poolManager.foreachWorker(func(w WorkerVerifier) {
		previous = append(previous, w.Decider().Prover().SetOption(name, value))
	})
	return rt.Head(previous)
}

/* Verifier pool management */

func (b *VerificationPoolManagerBase) setupWorkerPool() { b.requireOrdinarySourcePool();
	b.workerVerifiers = []WorkerVerifier{}

	poolConfig := pool.NewGenericObjectPoolConfig()
	poolConfig.SetMaxTotal(b.numberOfWorkers)
	poolConfig.SetMaxIdle(b.numberOfWorkers) /* Prevent pool from shutting down idle prover instances */
	poolConfig.SetBlockWhenExhausted(true)

	factory := pool.SynchronizedPooledFactory[WorkerVerifier](b.workerVerifierPoolableObjectFactory.Get(
		func() *WorkerVerifierPoolableObjectFactoryT { return &WorkerVerifierPoolableObjectFactoryT{poolManager: b} }))

	b.workerVerifierPool = pool.NewGenericObjectPool[WorkerVerifier](factory, poolConfig)

	b.workerVerifierPool.AddObjects(poolConfig.GetMaxTotal())

	rt.Assert(len(b.workerVerifiers) == poolConfig.GetMaxTotal(), nil)
	b.foreachWorker(func(w WorkerVerifier) { w.Start() })

	b.threadPool = newForkJoinPool(poolConfig.GetMaxTotal(), NewWorkerBorrowingForkJoinThreadFactory(b))
}

func (b *VerificationPoolManagerBase) resetWorkerPool() { b.requireOrdinarySourcePool();
	b.foreachWorker(func(w WorkerVerifier) { w.Reset() })
}

func (b *VerificationPoolManagerBase) teardownWorkerPool() { b.requireOrdinarySourcePool();
    observed:=b.scopedTerminal
    awaitTerminated:=false
    if observed!=nil{observed.poolStopCompleted=false}
	// attempt every teardown step even if an earlier one fails: aborting the teardown half-way
	// would leak the prover processes of the workers that have not been stopped yet. This matters
	// in particular for cancelled verifications, where the teardown runs on an interrupted thread
	// and a blocking step (e.g. waiting for a destroyed prover process) may throw
	// InterruptedException. The first failure is rethrown after all steps have been attempted.
	firstFailure := rt.None[error]()
	attempt := func(step func()) {
		rt.TryCatch(func() struct{} {
			step()
			return struct{}{}
		}, func(e error) (struct{}, bool) {
			if !siliconIsException(e) {
				return struct{}{}, false
			}
			if firstFailure.IsEmpty() {
				firstFailure = rt.Some(e)
			}
			return struct{}{}, true
		}, nil)
	}

	if b.workerVerifiers != nil {
		b.foreachWorker(func(worker WorkerVerifier) { attempt(worker.Stop) })

		attempt(func() { b.threadPool.shutdown() })
        attempt(func() {
            terminated:=b.threadPool.awaitTermination(10*time.Second)
            if observed!=nil{awaitTerminated=terminated}
        })
	}

	if b.workerVerifierPool != nil {
		attempt(b.workerVerifierPool.Close)
	}

    // A successful Stop return can still follow a false awaitTermination
    // or the source suppressed InterruptedException. Neither certifies
    // this exact pool's stopped task producers.
    if observed!=nil&&awaitTerminated&&firstFailure.IsEmpty()&&
        b.workerVerifiers!=nil&&b.workerVerifierPool!=nil&&b.threadPool==observed.pool{
        observed.poolStopCompleted=true
    }
	if e, ok := firstFailure.Unpack(); ok {
		if e == context.Canceled {
			// context.Canceled stands for InterruptedException. In Scala, the interrupt flag, which was cleared when `e` was
			// thrown, is restored here instead of rethrowing so that the remaining teardown of the enclosing verifier is not
			// aborted by this expected exception. A goroutine has no such flag, hence there is nothing to restore.
			b.mainVerifier.Logger().Warn("interrupted while tearing down the verifier pool", e)
		} else {
			panic(e)
		}
	}
}

// WorkerVerifierPoolableObjectFactoryT is the private object workerVerifierPoolableObjectFactory
// extends BasePooledObjectFactory[Worker].
type WorkerVerifierPoolableObjectFactoryT struct {
	poolManager *VerificationPoolManagerBase // the enclosing instance
}

func (f *WorkerVerifierPoolableObjectFactoryT) Create() WorkerVerifier {
	worker := f.poolManager.Self().(VerificationPoolManager).CreateWorker()
	f.poolManager.workerVerifiers = rt.Prepend(worker, f.poolManager.workerVerifiers)

	return worker
}

func (f *WorkerVerifierPoolableObjectFactoryT) Wrap(arg WorkerVerifier) *pool.PooledObject[WorkerVerifier] {
	return pool.NewDefaultPooledObject(arg)
}

/* Verification task management */

func (b *VerificationPoolManagerBase) QueueVerificationTask(task func(WorkerVerifier) []VerificationResult) concurrencyFuture[[]VerificationResult] { b.requireOrdinarySourcePool();
	thread := currentForkJoinWorkerThread()
	if _, ok := thread.(*WorkerBorrowingForkJoinWorkerThread); ok {
		return NewWorkerAwareForkJoinTask(task).fork()
	}
	return b.threadPool.submit(&NewWorkerAwareForkJoinTask(task).forkJoinTask)
}

/* Lifetime */

func (b *VerificationPoolManagerBase) Start() { if b.sourcePool!=nil{if b.sourcePool.base!=b||b.Self()!=b.sourcePool.self||!sourceVerificationPoolStart(b.sourcePool.self){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected VerificationPoolManager start held"})};return};b.requireOrdinarySourcePool();
	b.setupWorkerPool()
}

func (b *VerificationPoolManagerBase) Reset() { b.requireOrdinarySourcePool();
	b.resetWorkerPool()
}

func (b *VerificationPoolManagerBase) Stop() { if b.sourcePool!=nil{if b.sourcePool.base!=b||b.Self()!=b.sourcePool.self||!sourceVerificationPoolStop(b.sourcePool.self){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected VerificationPoolManager stop held"})};return};b.requireOrdinarySourcePool();
	b.teardownWorkerPool()
}

type WorkerBorrowingForkJoinThreadFactory struct {
	poolManager *VerificationPoolManagerBase // the enclosing instance
}

func NewWorkerBorrowingForkJoinThreadFactory(poolManager *VerificationPoolManagerBase) *WorkerBorrowingForkJoinThreadFactory {
	return &WorkerBorrowingForkJoinThreadFactory{poolManager: poolManager}
}

func (f *WorkerBorrowingForkJoinThreadFactory) NewThread(forkJoinPool *forkJoinPool) forkJoinWorkerThread {
	return NewWorkerBorrowingForkJoinWorkerThread(f.poolManager, forkJoinPool)
}

type WorkerBorrowingForkJoinWorkerThread struct {
	forkJoinWorkerThreadBase
	poolManager *VerificationPoolManagerBase // the enclosing instance

	// each thread has its own worker verifier that does not change.
	worker WorkerVerifier
}

func NewWorkerBorrowingForkJoinWorkerThread(poolManager *VerificationPoolManagerBase, pool *forkJoinPool) *WorkerBorrowingForkJoinWorkerThread {
	return &WorkerBorrowingForkJoinWorkerThread{forkJoinWorkerThreadBase: forkJoinWorkerThreadBase{pool: pool}, poolManager: poolManager}
}

func (t *WorkerBorrowingForkJoinWorkerThread) Worker() WorkerVerifier     { return t.worker }
func (t *WorkerBorrowingForkJoinWorkerThread) SetWorker(v WorkerVerifier) { t.worker = v }

func (t *WorkerBorrowingForkJoinWorkerThread) OnStart() {
	t.worker = t.poolManager.workerVerifierPool.BorrowObject()
}

func (t *WorkerBorrowingForkJoinWorkerThread) OnTermination(exception error) {
	if t.worker != nil {
		t.poolManager.workerVerifierPool.ReturnObject(t.worker)
	}
}

type WorkerAwareForkJoinTask struct {
	forkJoinTask
	task func(WorkerVerifier) []VerificationResult
}

func NewWorkerAwareForkJoinTask(task func(WorkerVerifier) []VerificationResult) *WorkerAwareForkJoinTask {
	x := &WorkerAwareForkJoinTask{task: task}
	x.compute = x.Compute
	return x
}

func (x *WorkerAwareForkJoinTask) Compute() []VerificationResult {
	// get the worker verifier of the current thread
	workerThread := currentForkJoinWorkerThread().(*WorkerBorrowingForkJoinWorkerThread)
	workerVerifier := workerThread.worker
	return x.task(workerVerifier)
}

// DefaultVerificationPoolManager is class DefaultVerificationPoolManager(mainVerifier: MainVerifier)
// extends VerificationPoolManager(mainVerifier), with `type Worker = WorkerVerifier`.
type DefaultVerificationPoolManager struct {
	VerificationPoolManagerBase
}

func NewDefaultVerificationPoolManager(mainVerifier MainVerifier) *DefaultVerificationPoolManager {
 if m,k:=mainVerifier.(*DefaultMainVerifierImpl);k&&m.sourceMain!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected main native pool constructor held"})}
	x := &DefaultVerificationPoolManager{}
	x.InitSelf(x)
	x.InitVerificationPoolManager(mainVerifier)
	return x
}

func (x *DefaultVerificationPoolManager) CreateWorker() WorkerVerifier {
 if x.sourcePool!=nil{if !sourceVerificationPoolKnown(x)||!x.sourcePool.adding||x.sourcePool.started||x.sourcePool.pending!=nil||!x.sourcePool.workers.Known()||x.sourcePool.workers.Len()>=int(x.sourcePool.count){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected pool worker factory authority held"})};return x.sourcePool.main.CreateWorkerVerifier()}
	return x.mainVerifier.CreateWorkerVerifier()
}

/*
 * The members of java.util.concurrent.ForkJoinPool, ForkJoinWorkerThread and RecursiveTask used above.
 *
 * What the callers rely on is kept: at most `parallelism` threads, each running OnStart and OnTermination around its tasks;
 * a task forked by a pool thread goes to the deque of that thread, which takes its newest task first, whereas other threads
 * steal the oldest one; and a pool thread that waits for a task does not merely block. It runs the task itself if nobody has
 * started it, and otherwise runs tasks of the thread that did. Without this, verifiers waiting for else-branches they have
 * queued would block each other forever.
 *
 * Differences to Java: threads do not end after being idle for a while, but only on shutdown; no spare threads are started for
 * blocked ones; and threads look for tasks to steal in a fixed instead of a random order.
 */

// forkJoinWorkerThread is java.util.concurrent.ForkJoinWorkerThread; a goroutine stands for the thread.
type forkJoinWorkerThread interface {
	OnStart()
	OnTermination(exception error)
	forkJoinState() *forkJoinWorkerThreadBase
}

type forkJoinWorkerThreadBase struct {
	pool  *forkJoinPool
	deque []*forkJoinTask // guarded by pool.mu, oldest task first
}

func (t *forkJoinWorkerThreadBase) forkJoinState() *forkJoinWorkerThreadBase { return t }

// forkJoinThreads maps the ids of the goroutines that stand for pool threads to these threads.
var forkJoinThreads sync.Map

// currentForkJoinWorkerThread is Thread.currentThread(), or nil if the current goroutine is no pool thread.
func currentForkJoinWorkerThread() forkJoinWorkerThread {
	if thread, ok := forkJoinThreads.Load(forkJoinGoroutineId()); ok {
		return thread.(forkJoinWorkerThread)
	}
	return nil
}

// forkJoinGoroutineId reads the id from the stack header "goroutine <id> [", the only place where Go exposes it.
func forkJoinGoroutineId() uint64 {
	buffer := make([]byte, 64)
	header := bytes.TrimPrefix(buffer[:runtime.Stack(buffer, false)], []byte("goroutine "))
	id, _, _ := bytes.Cut(header, []byte(" "))
	n, err := strconv.ParseUint(string(id), 10, 64)
	if err != nil {
		panic(rt.NewIllegalStateException("unexpected goroutine header: " + string(header)))
	}
	return n
}

// forkJoinPool is java.util.concurrent.ForkJoinPool(parallelism, factory, null, false).
type forkJoinPool struct {
	parallelism int
	factory     *WorkerBorrowingForkJoinThreadFactory

	mu          sync.Mutex
	changed     *sync.Cond // signalled whenever one of the fields below, a deque or the state of a task changes
	submissions []*forkJoinTask
	threads     []forkJoinWorkerThread // all threads that have not terminated
	idle        int                    // the number of threads waiting for a task
	isShutdown  bool
    // Selected actual worker body reservations, guarded by mu.
    observeTerminalRuns bool
    activeTerminalRuns int
}

func newForkJoinPool(parallelism int, factory *WorkerBorrowingForkJoinThreadFactory) *forkJoinPool {
	p := &forkJoinPool{parallelism: parallelism, factory: factory}
	p.changed = sync.NewCond(&p.mu)
	return p
}

// submit queues a task from outside of the pool.
func (p *forkJoinPool) submit(task *forkJoinTask) *forkJoinTask {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.isShutdown {
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.util.concurrent.RejectedExecutionException", "")})
	}
	task.pool = p
	p.submissions = append(p.submissions, task)
	p.signalWork()
	return task
}

// signalWork wakes up waiting threads and starts another one if there are more queued tasks than waiting threads.
// p.mu has to be held.
func (p *forkJoinPool) signalWork() {
	queued := len(p.submissions)
	for _, t := range p.threads {
		queued += len(t.forkJoinState().deque)
	}
	if queued > p.idle && len(p.threads) < p.parallelism {
		thread := p.factory.NewThread(p)
		p.threads = append(p.threads, thread)
        if p.observeTerminalRuns{
            p.activeTerminalRuns++
            go func(){
                defer func(){
                    p.mu.Lock()
                    p.activeTerminalRuns--
                    p.mu.Unlock()
                }()
                p.run(thread)
            }()
        }else{go p.run(thread)}
	}
	p.changed.Broadcast()
}

// run is ForkJoinWorkerThread.run.
func (p *forkJoinPool) run(thread forkJoinWorkerThread) {
	id := forkJoinGoroutineId()
	forkJoinThreads.Store(id, thread)
	defer forkJoinThreads.Delete(id)

	_, exception := rt.Try(func() struct{} {
		thread.OnStart()
		for task := p.nextTask(thread); task != nil; task = p.nextTask(thread) {
			task.exec(thread)
		}
		return struct{}{}
	})
	_, terminationException := rt.Try(func() struct{} {
		thread.OnTermination(exception)
		return struct{}{}
	})
	if exception == nil {
		exception = terminationException
	}

	p.mu.Lock()
	p.threads = slices.DeleteFunc(p.threads, func(t forkJoinWorkerThread) bool { return t == thread })
	if exception != nil {
		p.signalWork() // replace the thread if there are tasks left
	}
	p.changed.Broadcast()
	p.mu.Unlock()

	if exception != nil {
		rt.PrintStackTrace(os.Stderr, exception) // the default handler of uncaught exceptions
	}
}

// nextTask waits for a task. The result is nil if the pool has been shut down and no thread can queue tasks any more.
func (p *forkJoinPool) nextTask(thread forkJoinWorkerThread) *forkJoinTask {
	p.mu.Lock()
	defer p.mu.Unlock()
	own := thread.forkJoinState()
	for {
		if n := len(own.deque); n > 0 {
			task := own.deque[n-1]
			own.deque = own.deque[:n-1]
			return task
		}
		for _, t := range p.threads {
			if task := t.forkJoinState().steal(); task != nil {
				return task
			}
		}
		if len(p.submissions) > 0 {
			task := p.submissions[0]
			p.submissions = p.submissions[1:]
			return task
		}
		p.idle++
		if p.isShutdown && p.idle == len(p.threads) {
			// This thread terminates. The remaining ones notice as soon as it has left p.threads.
			p.idle--
			return nil
		}
		p.changed.Wait()
		p.idle--
	}
}

// steal removes the oldest task, if there is one. pool.mu has to be held.
func (t *forkJoinWorkerThreadBase) steal() *forkJoinTask {
	if len(t.deque) == 0 {
		return nil
	}
	task := t.deque[0]
	t.deque = t.deque[1:]
	return task
}

// shutdown lets the pool run the tasks queued so far, but rejects new submissions.
func (p *forkJoinPool) shutdown() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.isShutdown = true
	p.changed.Broadcast()
}

// awaitTermination waits until all threads have terminated after a shutdown, and returns false on a timeout.
func (p *forkJoinPool) awaitTermination(timeout time.Duration) bool {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.waitUntil(func() bool { return p.isShutdown && len(p.threads) == 0 }, timeout)
}

// waitUntil waits for a condition, forever if the timeout is negative. p.mu has to be held.
func (p *forkJoinPool) waitUntil(condition func() bool, timeout time.Duration) bool {
	expired := false
	if timeout >= 0 {
		timer := time.AfterFunc(timeout, func() {
			p.mu.Lock()
			defer p.mu.Unlock()
			expired = true
			p.changed.Broadcast()
		})
		defer timer.Stop()
	}
	for !condition() {
		if expired {
			return false
		}
		p.changed.Wait()
	}
	return true
}

// forkJoinTask is java.util.concurrent.RecursiveTask[Seq[VerificationResult]].
type forkJoinTask struct {
	compute func() []VerificationResult
	pool    *forkJoinPool // set when the task is queued

	// guarded by pool.mu
	runner    forkJoinWorkerThread // the thread that has started the task
	done      bool
	cancelled bool
	result    []VerificationResult
	exception error
}

// fork queues the task in the deque of the current thread, which has to be a pool thread.
func (t *forkJoinTask) fork() *forkJoinTask {
	thread := currentForkJoinWorkerThread().forkJoinState()
	p := thread.pool
	p.mu.Lock()
	defer p.mu.Unlock()
	t.pool = p
	thread.deque = append(thread.deque, t)
	p.signalWork()
	return t
}

// exec runs the task on the current thread, unless it has been cancelled. Exceptions are kept for the callers of Get.
func (t *forkJoinTask) exec(thread forkJoinWorkerThread) {
	t.pool.mu.Lock()
	if t.done {
		t.pool.mu.Unlock()
		return
	}
	t.runner = thread
	t.pool.mu.Unlock()

	result, exception := rt.Try(t.compute)

	t.pool.mu.Lock()
	defer t.pool.mu.Unlock()
	if !t.done {
		t.result, t.exception, t.done = result, exception, true
	}
	t.pool.changed.Broadcast()
}

// await waits until the task is done, forever if the timeout is negative. It returns false on a timeout.
func (t *forkJoinTask) await(timeout time.Duration) bool {
	p := t.pool
	start := time.Now()
	thread := currentForkJoinWorkerThread()
	p.mu.Lock()
	defer p.mu.Unlock()
	if thread == nil || thread.forkJoinState().pool != p {
		return p.waitUntil(func() bool { return t.done }, timeout)
	}

	own := thread.forkJoinState()
	for {
		var next *forkJoinTask
		ready := func() bool {
			if t.done {
				return true
			}
			if i := slices.Index(own.deque, t); i >= 0 {
				own.deque = slices.Delete(own.deque, i, i+1)
				next = t
			} else if t.runner != nil && t.runner != thread {
				next = t.runner.forkJoinState().steal()
			}
			return next != nil
		}
		remaining := timeout
		if timeout >= 0 {
			remaining = max(0, timeout-time.Since(start))
		}
		if !p.waitUntil(ready, remaining) {
			return false
		}
		if next == nil {
			return true
		}
		p.mu.Unlock()
		next.exec(thread)
		p.mu.Lock()
	}
}

func (t *forkJoinTask) Get() []VerificationResult {
	t.await(-1)
	return t.report()
}

// Get2 is get(timeout, unit); the unit is a time.Duration.
func (t *forkJoinTask) Get2(timeout int64, unit any) []VerificationResult {
	if !t.await(max(0, time.Duration(timeout)*unit.(time.Duration))) {
		panic(&siliconTimeoutException{rt.NewThrowable("java.util.concurrent.TimeoutException", "")})
	}
	return t.report()
}

// report returns the result of a completed task or throws its exception, wrapped in an ExecutionException.
func (t *forkJoinTask) report() []VerificationResult {
	t.pool.mu.Lock()
	defer t.pool.mu.Unlock()
	if t.cancelled {
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.util.concurrent.CancellationException", "")})
	}
	if t.exception != nil {
		wrapped := &reportingExecutionException{rt.NewThrowable("java.util.concurrent.ExecutionException", rt.Str(t.exception))}
		wrapped.Cause = t.exception
		panic(wrapped)
	}
	return t.result
}

// Cancel prevents a task that is not done from delivering a result. As in Java, a running task is not interrupted.
func (t *forkJoinTask) Cancel(mayInterruptIfRunning bool) bool {
	t.pool.mu.Lock()
	defer t.pool.mu.Unlock()
	if !t.done {
		t.done, t.cancelled = true, true
		t.pool.changed.Broadcast()
	}
	return t.cancelled
}

func (t *forkJoinTask) IsCancelled() bool {
	t.pool.mu.Lock()
	defer t.pool.mu.Unlock()
	return t.cancelled
}

func (t *forkJoinTask) IsDone() bool {
	t.pool.mu.Lock()
	defer t.pool.mu.Unlock()
	return t.done
}
