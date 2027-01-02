// Runtime representation for Scala Promise/Future used by Gobra's direct port.
package util

import (
	"sync"

	"gobra-direct/viper/rt"
)

type FutureValue[T any] struct {
	Result  T
	Failure any
}

type Future[T any] struct {
	done  chan struct{}
	value FutureValue[T]
	once  sync.Once
}

func NewFuture[T any]() *Future[T] { return &Future[T]{done: make(chan struct{})} }
func (f *Future[T]) Complete(result FutureValue[T]) bool {
	completed := false
	f.once.Do(func() {
		f.value = result
		close(f.done)
		completed = true
	})
	return completed
}
func (f *Future[T]) Value() (FutureValue[T], bool) {
	select {
	case <-f.done:
		return f.value, true
	default:
		return FutureValue[T]{}, false
	}
}
func (f *Future[T]) Await() T {
	<-f.done
	if f.value.Failure != nil {
		panic(f.value.Failure)
	}
	return f.value.Result
}

type FutureExecutor interface{ Execute(func()) }

func MapFuture[T, R any](executor FutureExecutor, f *Future[T], mapper func(T) R) *Future[R] {
	return MapFutureWithProducerJoin(executor,f,mapper,nil)
}

// The actual scoped source Check continuation uses the same native map.
// Observe its waiting goroutine and submitted callback separately: the
// waiter can exit after enqueue while the producer remains outstanding.
// The ready-failure shortcut below creates neither producer. No change to
// native failure transfer or existing source rejection limitations.
func MapFutureWithProducerJoin[T,R any](executor FutureExecutor,f *Future[T],mapper func(T)R,reserve func()func()) *Future[R] {
	out := NewFuture[R]()
	// Scala 2.13 DefaultPromise.map short-circuits a failure already
	// present when map is invoked, without submitting a transformation.
	// Otherwise a rejected executor could replace the original failure.
	if value, ready := f.Value(); ready && value.Failure != nil {
		out.Complete(FutureValue[R]{Failure: value.Failure})
		return out
	}
	StartJoinedTaskProducer(reserve,func() {
		<-f.done
		// Scala Future.map fails its result when the execution context
		// rejects scheduling. The native pool throws this same named
		// throwable synchronously from Execute, outside the mapper.
		defer func() {
			if failure := recover(); failure != nil {
				if rejected, ok := failure.(*rt.Throwable); ok && rejected != nil &&
					rejected.Name == "java.util.concurrent.RejectedExecutionException" {
					out.Complete(FutureValue[R]{Failure: rejected})
					return
				}
				panic(failure)
			}
		}()
		SubmitJoinedTaskProducer(executor,reserve,func() {
			if f.value.Failure != nil {
				out.Complete(FutureValue[R]{Failure: f.value.Failure})
				return
			}
			defer func() {
				if p := recover(); p != nil {
					out.Complete(FutureValue[R]{Failure: p})
				}
			}()
			out.Complete(FutureValue[R]{Result: mapper(f.value.Result)})
		})
	})
	return out
}
