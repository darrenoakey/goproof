// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: deps akka-stream (library boundary, not a Viper source file)

package server

import (
	"math"
	"sync"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

// --- Akka boundary: Source.queue with OverflowStrategy.backpressure and Sink.asPublisher(false) ---

type nativeQueueOfferResult struct{ name string }

func (*nativeQueueOfferResult) Is_QueueOfferResult() {}
func (r *nativeQueueOfferResult) String() string     { return r.name }

var (
	nativeOfferEnqueued    = &nativeQueueOfferResult{"Enqueued"}
	nativeOfferDropped     = &nativeQueueOfferResult{"Dropped"}
	nativeOfferQueueClosed = &nativeQueueOfferResult{"QueueClosed"}
)

// runSourceQueue is Source.queue[Envelope](bufferSize, OverflowStrategy.backpressure)
// .toMat(Sink.asPublisher(false))(Keep.both).run()
func runSourceQueue(bufferSize int) (SourceQueueWithComplete[Envelope], Publisher[Envelope]) {
	q := &nativeSourceQueue{capacity: bufferSize, completion: core.NewUnitPromise()}
	q.changed = sync.NewCond(&q.mu)
	return q, q
}

// nativeSourceQueue is both ends of the stream. With a full buffer, one offer may wait for a free slot.
type nativeSourceQueue struct {
	mu              sync.Mutex
	changed         *sync.Cond
	capacity        int
	buffer          []Envelope
	pending         rt.Option[rt.Tuple2[Envelope, *core.Promise[QueueOfferResult]]]
	demand          int64
	completing      bool
	closed          bool // queue will not send another element
	cancelled       bool
	failure         error // reported to the subscriber instead of its completion
	subscribed      bool
	publisherClosed bool // output has finished, including any in-flight OnNext
	completion      *core.UnitPromise
}

func (q *nativeSourceQueue) Offer(envelope Envelope) JobFuture[QueueOfferResult] {
	q.mu.Lock()
	defer q.mu.Unlock()
	if q.closed {
		detached := rt.NewThrowable("akka.stream.StreamDetachedException", "Stream is terminated. Materialized value is detached.")
		return jobFutureFailed[QueueOfferResult](&detached)
	}
	if q.completing {
		return jobFutureSuccessful[QueueOfferResult](nativeOfferDropped)
	}
	if len(q.buffer) < q.capacity {
		q.buffer = append(q.buffer, envelope)
		q.changed.Broadcast()
		return jobFutureSuccessful[QueueOfferResult](nativeOfferEnqueued)
	}
	if q.pending.IsDefined() {
		return jobFutureFailed[QueueOfferResult](rt.NewIllegalStateException(
			"Too many concurrent offers. Specified maximum is 1. You have to wait for one previous future to be resolved to send another request"))
	}
	promise := core.NewPromise[QueueOfferResult]()
	q.pending = rt.Some(rt.T2(envelope, promise))
	return promise
}
func (q *nativeSourceQueue) Complete() {
	q.mu.Lock()
	defer q.mu.Unlock()
	q.completing = true
	q.closeIfDrained()
}
func (q *nativeSourceQueue) WatchCompletion() UnitFuture { return q.completion }

func (q *nativeSourceQueue) closeIfDrained() {
	if q.completing && len(q.buffer) == 0 && q.pending.IsEmpty() {
		q.close(nil)
	}
}

// close ends the stream. The queue itself completes normally even if the subscriber gets a failure.
func (q *nativeSourceQueue) close(failure error) {
	if q.closed {
		return
	}
	q.closed, q.failure, q.buffer = true, failure, nil
	if !q.subscribed {
		q.publisherClosed = true // nothing is in flight to a subscriber
	}
	if pending, ok := q.pending.Unpack(); ok {
		pending.F2.TryComplete(nativeOfferQueueClosed, nil)
		q.pending = rt.None[rt.Tuple2[Envelope, *core.Promise[QueueOfferResult]]]()
	}
	q.completion.TryComplete(nil)
	q.changed.Broadcast()
}

func (q *nativeSourceQueue) Subscribe(subscriber Subscriber[Envelope]) {
	q.mu.Lock()
	if q.publisherClosed {
		cancelled, failure := q.cancelled, q.failure
		q.mu.Unlock()
		// Akka's OutputBoundaryPublisher replays only the terminal signal to late subscribers.
		subscriber.OnSubscribe(nativeCancelledSubscription{})
		if cancelled {
			shutdown := rt.NewThrowable("akka.stream.impl.ActorPublisher$NormalShutdownException", "Cannot subscribe to shut-down Publisher")
			subscriber.OnError(&shutdown)
		} else if failure != nil {
			subscriber.OnError(failure)
		} else {
			subscriber.OnComplete()
		}
		return
	}
	second := q.subscribed
	q.subscribed = true
	q.mu.Unlock()
	if second {
		subscriber.OnSubscribe(nativeCancelledSubscription{})
		subscriber.OnError(rt.NewIllegalStateException("ActorOutputBoundary only supports one subscriber (which is allowed, see reactive-streams specification, rule 1.12)"))
		return
	}
	subscriber.OnSubscribe(nativeQueueSubscription{q})
	go q.deliver(subscriber)
}

// deliver hands over elements on demand, followed by the termination signal.
func (q *nativeSourceQueue) deliver(subscriber Subscriber[Envelope]) {
	for {
		q.mu.Lock()
		for !q.closed && (q.demand == 0 || len(q.buffer) == 0) {
			q.changed.Wait()
		}
		if q.closed {
			q.publisherClosed = true
			cancelled, failure := q.cancelled, q.failure
			q.mu.Unlock()
			if cancelled {
				return
			}
			if failure != nil {
				subscriber.OnError(failure)
			} else {
				subscriber.OnComplete()
			}
			return
		}
		next := q.buffer[0]
		q.buffer[0] = nil
		q.buffer = q.buffer[1:]
		if q.demand != math.MaxInt64 {
			q.demand--
		}
		if pending, ok := q.pending.Unpack(); ok {
			q.buffer = append(q.buffer, pending.F1)
			q.pending = rt.None[rt.Tuple2[Envelope, *core.Promise[QueueOfferResult]]]()
			pending.F2.TryComplete(nativeOfferEnqueued, nil)
		}
		q.closeIfDrained()
		q.mu.Unlock()
		subscriber.OnNext(next)
	}
}

type nativeQueueSubscription struct{ queue *nativeSourceQueue }

func (s nativeQueueSubscription) Request(n int64) {
	q := s.queue
	q.mu.Lock()
	defer q.mu.Unlock()
	if n <= 0 {
		q.close(rt.NewIllegalArgumentException("The number of requested elements must be > 0 (see reactive-streams specification, rule 3.9)"))
		return
	}
	if n > math.MaxInt64-q.demand {
		q.demand = math.MaxInt64
	} else {
		q.demand += n
	}
	q.changed.Broadcast()
}
func (s nativeQueueSubscription) Cancel() {
	q := s.queue
	q.mu.Lock()
	defer q.mu.Unlock()
	if q.publisherClosed || q.failure != nil {
		return // cancellation cannot replace a terminal signal already published or a subscriber failure
	}
	q.cancelled = true
	q.close(nil)
}

type nativeCancelledSubscription struct{}

func (nativeCancelledSubscription) Request(int64) {}
func (nativeCancelledSubscription) Cancel()       {}
