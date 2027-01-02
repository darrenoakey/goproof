// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/QueueActor.scala

package server

import "gobra-direct/viper/server/core"

// --- Actor: MessageActor ---

type QueueActorObjT struct{ _ byte }
var QueueActorObj = &QueueActorObjT{}

func (*QueueActorObjT) Props(queue SourceQueueWithComplete[Envelope]) ActorProps {
	return ActorProps{Create:func() Actor { return NewQueueActor(queue) }}
}

type QueueActor struct{ queue SourceQueueWithComplete[Envelope] }
func NewQueueActor(queue SourceQueueWithComplete[Envelope]) *QueueActor { return &QueueActor{queue:queue} }

func (a *QueueActor) Receive(ctx ActorContext, msg any) bool {
	switch m:=msg.(type) {
	case *BackendReport:
		offerStatus:=a.queue.Offer(m.Msg())
		ctx.Sender().Tell(offerStatus)
	case *FinalBackendReport:
		a.queue.Complete()
		ctx.Self().Tell(core.PoisonPill)
	default:
	}
	return true
}

// Narrow stream contracts required by the original queue code; the actor contracts are in package core.
type SourceQueueWithComplete[T any] interface {
	Offer(T) JobFuture[QueueOfferResult]
	Complete()
}
type QueueOfferResult interface { Is_QueueOfferResult() }
type Publisher[T any] interface { Subscribe(Subscriber[T]) }
type Subscriber[T any] interface {
	OnSubscribe(Subscription)
	OnNext(T)
	OnError(error)
	OnComplete()
}
type Subscription interface {
	Request(int64)
	Cancel()
}
