// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/core/VerificationExecutionContext.scala
//
// The translation is package gobra-direct/viper/server/core, which programs can use without the server. These are its
// types, under the names the rest of package server uses.

package server

import "gobra-direct/viper/server/core"

type (
	VerificationExecutionContext        = core.VerificationExecutionContext
	DefaultVerificationExecutionContext = core.DefaultVerificationExecutionContext

	ExecutorService       = core.ExecutorService
	RunnableFuture        = core.RunnableFuture
	UnitFuture            = core.UnitFuture
	FutureTask[T any]     = core.FutureTask[T]
	CancellationException = core.CancellationException

	Actor               = core.Actor
	ActorRef            = core.ActorRef
	ActorContext        = core.ActorContext
	ActorProps          = core.ActorProps
	ActorSystem         = core.ActorSystem
	AskActorRef         = core.AskActorRef
	AskTimeoutException = core.AskTimeoutException
	StatusSuccessT      = core.StatusSuccessT
	StatusFailure       = core.StatusFailure
)
