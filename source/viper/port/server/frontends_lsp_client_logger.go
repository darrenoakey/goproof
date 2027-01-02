// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ClientLogger.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

type ClientLogger struct {
	coordinator *ClientCoordinator
	name        string
	level       string
	get         rt.Lazy[*logging.Logger]
}

func NewClientLogger(coordinator *ClientCoordinator, name string, level string) *ClientLogger {
	return &ClientLogger{coordinator: coordinator, name: name, level: level}
}

func (c *ClientLogger) Get() *logging.Logger {
	return c.get.Get(func() *logging.Logger { return c.createLoggerFor(c.name, c.level) })
}

// inspired from ViperLogger
func (c *ClientLogger) createLoggerFor(string_ string, str_level string) *logging.Logger {
	lc := logging.GetILoggerFactory()
	logger := logging.GetLogger(string_)

	clientAppender := NewClientAppender(c.coordinator)
	clientAppender.SetContext(lc)
	clientAppender.Start()

	logger.AddAppender(clientAppender)
	logger.SetLevel(logging.ToLevel(str_level, logging.LevelDebug)) // Level.toLevel(String) defaults to DEBUG
	logger.SetAdditive(false)                                       /* set to true if root should log too */
	return logger
}

type ClientLoggerObjT struct{ _ byte }

var ClientLoggerObj = &ClientLoggerObjT{}

// Apply has the upstream default level = "ERROR".
func (*ClientLoggerObjT) Apply(coordinator *ClientCoordinator, name string, level string) *ClientLogger {
	return NewClientLogger(coordinator, name, level)
}

type ClientAppender struct {
	logging.AppenderBase
	coordinator *ClientCoordinator
}

func NewClientAppender(coordinator *ClientCoordinator) *ClientAppender {
	return &ClientAppender{coordinator: coordinator}
}

func (a *ClientAppender) Append(event *logging.LoggingEvent) {
	getParams := func(logLevel *rt.EnumValue) *LogParams {
		return NewLogParams(event.GetMessage(), logLevel.Id())
	}

	client, ok := a.coordinator.Client().Unpack()
	if !ok {
		return
	}
	switch event.GetLevel() {
	case logging.LevelOff:
	case logging.LevelError:
		client.NotifyLog(getParams(LogLevel.Info()))
	case logging.LevelWarn:
		client.NotifyLog(getParams(LogLevel.Info()))
	case logging.LevelInfo:
		client.NotifyLog(getParams(LogLevel.Info()))
	case logging.LevelDebug:
		client.NotifyLog(getParams(LogLevel.Debug()))
	case logging.LevelTrace:
		client.NotifyLog(getParams(LogLevel.LowLevelDebug()))
	default:
		client.NotifyLog(getParams(LogLevel.LowLevelDebug()))
	}
}
