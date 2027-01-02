// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/MultiLogger.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// combines multiple loggers such that each log message is logged to all `loggers`
type MultiLogger struct {
	name string
	loggers []*logging.Logger
	get rt.Lazy[*logging.Logger]
}

func NewMultiLogger(name string, loggers []*logging.Logger) *MultiLogger {
	return &MultiLogger{name: name, loggers: loggers}
}

func (m *MultiLogger) Get() *logging.Logger {
	return m.get.Get(func() *logging.Logger { return m.createLoggerFor(m.name, m.loggers) })
}

func (*MultiLogger) createLoggerFor(name string, loggers []*logging.Logger) *logging.Logger {
	rt.Require(len(loggers) != 0, nil)
	logger := logging.GetLogger(name)
	for _, l := range loggers {
		for _, appender := range l.IteratorForAppenders() {
			logger.AddAppender(appender)
		}
	}
	logger.SetLevel(loggers[0].GetLevel())
	logger.SetAdditive(loggers[0].IsAdditive())
	return logger
}

type MultiLoggerObjT struct{ _ byte }
var MultiLoggerObj = &MultiLoggerObjT{}
func (*MultiLoggerObjT) Apply(name string, loggers []*logging.Logger) *MultiLogger {
	return NewMultiLogger(name, loggers)
}
