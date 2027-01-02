// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/logger/ViperLogger.scala

package silver

import (
	"sync"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// ViperLogger is the factory for Logger instances.
//
// name: The name of the logger.
// file: Either Some file to which the logger will be written,
//
//	or None, in which case logs will be written to STDOUT.
//
// level: The level of detail for this logger (should be one of the
//
//	following values:
//	@see [[ch.qos.logback.classic.Level.toLevel]])
//
// returns: The logger factory that will lazily produce a singleton
//
//	logger once ViperLogger.get is evaluated.
//
// author: Based on https://stackoverflow.com/questions/16910955/programmatically-configure-logback-appender
type ViperLogger struct {
	name  string
	file  rt.Option[string]
	level string
	get   rt.Lazy[*logging.Logger]
}

func NewViperLogger(name string, file rt.Option[string], level string) *ViperLogger {
	return &ViperLogger{name: name, file: file, level: level}
}

func (x *ViperLogger) Name() string            { return x.name }
func (x *ViperLogger) File() rt.Option[string] { return x.file }
func (x *ViperLogger) Level() string           { return x.level }

// Get is the lazy val get: Logger = createLoggerFor(name, file, level).
func (x *ViperLogger) Get() *logging.Logger {
	return x.get.Get(func() *logging.Logger {
		return x.createLoggerFor(x.name, x.file, x.level)
	})
}

// createLoggerFor: Borrowed from
func (x *ViperLogger) createLoggerFor(str string, file rt.Option[string], str_level string) *logging.Logger {
	var lc *logging.LoggerContext
	var logger *logging.Logger
	// ME: Must synchronize to avoid getting ClassCastExceptions when getting substitute loggers,
	// see Silicon issue #968
	viperLoggerMu.Lock()
	lc = logging.GetILoggerFactory()
	logger = logging.GetLogger(str)
	viperLoggerMu.Unlock()
	if f_name, ok := file.Unpack(); ok {
		fileAppender := &logging.FileAppender{}
		fileAppender.SetFile(f_name)
		fileAppender.SetEncoder(x.createEncoder(lc, "%date %level [%thread] %logger{10} [%file:%line] %msg%n"))
		fileAppender.SetContext(lc)
		fileAppender.Start()
		logger.AddAppender(fileAppender)
	} else {
		stdOutApender := &logging.ConsoleAppender{}
		stdOutApender.SetTarget("System.out")
		stdOutApender.SetEncoder(x.createEncoder(lc, "%msg%n"))
		stdOutApender.SetContext(lc)
		stdOutApender.Start()
		logger.AddAppender(stdOutApender)
	}
	logger.SetLevel(logging.ToLevel(str_level, logging.LevelDebug))
	logger.SetAdditive(false) /* set to true if root should log too */
	return logger
}

func (x *ViperLogger) createEncoder(lc *logging.LoggerContext, pattern string) *logging.PatternLayoutEncoder {
	ple := &logging.PatternLayoutEncoder{}
	ple.SetPattern(pattern)
	ple.SetContext(lc)
	ple.Start()
	return ple
}

// ViperLoggerObjT is the object ViperLogger.
type ViperLoggerObjT struct{ _ byte }

var ViperLoggerObj = &ViperLoggerObjT{}

// Apply is ViperLogger.apply(name, file, level).
func (*ViperLoggerObjT) Apply(name string, file string, level string) *ViperLogger {
	return NewViperLogger(name, rt.Some(file), level)
}

// ViperStdOutLoggerT is the object ViperStdOutLogger.
type ViperStdOutLoggerT struct{ _ byte }

var ViperStdOutLogger = &ViperStdOutLoggerT{}

// Apply is ViperStdOutLogger.apply(name, level).
func (*ViperStdOutLoggerT) Apply(name string, level string) *ViperLogger {
	return NewViperLogger(name, rt.None[string](), level)
}

// SilentLoggerT is the object SilentLogger.
type SilentLoggerT struct{ _ byte }

var SilentLogger = &SilentLoggerT{}

// Apply is SilentLogger.apply() = new ViperLogger("", None, "OFF").
func (*SilentLoggerT) Apply() *ViperLogger {
	return NewViperLogger("", rt.None[string](), "OFF")
}

// viperLoggerMu is the monitor of ViperLogger.synchronized.
var viperLoggerMu sync.Mutex
