// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/MessageReportingTask.scala

package server

import (
	"fmt"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type MessageReportingTask[T any] interface {
	MessageStreamingTask[T, silver.Message]
	ViperPost
	Is_MessageReportingTask()
	Executor() VerificationExecutionContext
	Logger() *logging.Logger
	EnqueueMessage2(msg silver.Message)
	RegisterTaskEnd2(success bool)
}

// MessageReportingTask_EnqueueMessage2 forwards the wrapped message to the parent task.
func MessageReportingTask_EnqueueMessage2[T any](self MessageReportingTask[T], msg silver.Message) {
	self.EnqueueMessage(self.Pack(msg), self.Logger())
}

func MessageReportingTask_RegisterTaskEnd2[T any](self MessageReportingTask[T], success bool) {
	self.RegisterTaskEnd(success, self.Logger())
}

// Implementation of the Reporter interface used by the backend.
type ActorReporter struct {
	silver.PluginAwareReporterBase
	task interface {
		Logger() *logging.Logger
		EnqueueMessage2(silver.Message)
	}
	name string
}

func NewActorReporter(task interface {
	Logger() *logging.Logger
	EnqueueMessage2(silver.Message)
}, tag string) *ActorReporter {
	r := &ActorReporter{task: task}
	r.InitPluginAwareReporterBase(r)
	r.name = fmt.Sprintf("ViperServer_%s", tag)
	return r
}

func (r *ActorReporter) Name() string { return r.name }

func (r *ActorReporter) DoReport(msg silver.Message) {
	r.task.Logger().Trace(fmt.Sprintf("ActorReport received msg %s", rt.Str(msg)))
	switch m := msg.(type) {
	case *silver.EntityFailureMessage:
		if m.Concerning().Info().IsCached() { return }
	case *silver.EntitySuccessMessage:
		if m.Concerning().Info().IsCached() {
			// Do not re-send messages about AST nodes that have been cached;
			// the information about these nodes is going to be reported anyway.
			return
		}
	}
	r.task.EnqueueMessage2(msg)
}
