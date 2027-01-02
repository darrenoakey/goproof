// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/GobraExecutionContext.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import (
	"gobra-direct/viper/server/core"
	"time"
)

type GobraExecutionContext interface {
	core.VerificationExecutionContext
	TerminateAndAssertInexistanceOfTimeout()
}

type DefaultGobraExecutionContext struct {
	*core.DefaultVerificationExecutionContext
}

var _ GobraExecutionContext = (*DefaultGobraExecutionContext)(nil)

func (x *DefaultGobraExecutionContext) TerminateAndAssertInexistanceOfTimeout() {
	const timeoutMs int64 = 1000 // 1 sec
	startTime := time.Now().UnixMilli()
	// A larger termination timeout distinguishes timeout from slow termination.
	x.Terminate(10 * timeoutMs)
	terminateDurationMs := time.Now().UnixMilli() - startTime
	if !(terminateDurationMs < timeoutMs) {
		panic("assertion failed")
	}
}
