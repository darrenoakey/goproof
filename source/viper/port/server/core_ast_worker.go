// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/AstWorker.scala

package server

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

type ViperFileNotFoundExceptionT struct{ AstConstructionExceptionBase }

var ViperFileNotFoundException = newViperFileNotFoundException()

func newViperFileNotFoundException() *ViperFileNotFoundExceptionT {
	e := &ViperFileNotFoundExceptionT{}
	e.InitVerificationServerException("viper.server.core.ViperFileNotFoundException$")
	return e
}

type AstConstructionInterruptedT struct{ AstConstructionExceptionBase }

var AstConstructionInterrupted = newAstConstructionInterrupted()

func newAstConstructionInterrupted() *AstConstructionInterruptedT {
	e := &AstConstructionInterruptedT{}
	e.InitVerificationServerException("viper.server.core.AstConstructionInterrupted$")
	return e
}

type InvalidArgumentsExceptionT struct{ AstConstructionExceptionBase }

var InvalidArgumentsException = newInvalidArgumentsException()

func newInvalidArgumentsException() *InvalidArgumentsExceptionT {
	e := &InvalidArgumentsExceptionT{}
	e.InitVerificationServerException("viper.server.core.InvalidArgumentsException$")
	return e
}

type AstConstructionFailureExceptionT struct{ AstConstructionExceptionBase }

var AstConstructionFailureException = newAstConstructionFailureException()

func newAstConstructionFailureException() *AstConstructionFailureExceptionT {
	e := &AstConstructionFailureExceptionT{}
	e.InitVerificationServerException("viper.server.core.AstConstructionFailureException$")
	return e
}

type OutOfResourcesExceptionT struct{ AstConstructionExceptionBase }

var OutOfResourcesException = newOutOfResourcesException()

func newOutOfResourcesException() *OutOfResourcesExceptionT {
	e := &OutOfResourcesExceptionT{}
	e.InitVerificationServerException("viper.server.core.OutOfResourcesException$")
	return e
}

type ServerCrashException struct {
	rt.Exception
	e error
}

func NewServerCrashException(e error) *ServerCrashException {
	x := &ServerCrashException{rt.Exception{Throwable: rt.NewThrowable("viper.server.core.ServerCrashException", rt.Str(e))}, e}
	x.Cause = e
	return x
}
func (x *ServerCrashException) E() error { return x.e }
func (*ServerCrashException) ProductPrefix() string { return "ServerCrashException" }
func (x *ServerCrashException) ProductElements() []any { return []any{x.e} }

type AstWorker struct {
	MessageStreamingTaskBase[rt.Option[*silver.Program], silver.Message]
	ViperPostBase
	file string
	args []string
	logger *logging.Logger
	config *ViperConfig
	loader rt.Option[silver.FileLoader]
	executor VerificationExecutionContext
}

func NewAstWorker(file string, args []string, logger *logging.Logger, config *ViperConfig, loader rt.Option[silver.FileLoader], executor VerificationExecutionContext) *AstWorker {
	w := &AstWorker{file: file, args: args, logger: logger, config: config, loader: loader, executor: executor}
	w.InitMessageStreamingTask(w, core.NewFutureTask[rt.Option[*silver.Program]])
	return w
}

func (*AstWorker) Is_MessageReportingTask() {}
func (w *AstWorker) File() string { return w.file }
func (w *AstWorker) Args() []string { return w.args }
func (w *AstWorker) Logger() *logging.Logger { return w.logger }
func (w *AstWorker) Executor() VerificationExecutionContext { return w.executor }
func (w *AstWorker) EnqueueMessage2(msg silver.Message) {
	MessageReportingTask_EnqueueMessage2[rt.Option[*silver.Program]](w, msg)
}
func (w *AstWorker) RegisterTaskEnd2(success bool) {
	MessageReportingTask_RegisterTaskEnd2[rt.Option[*silver.Program]](w, success)
}

func (w *AstWorker) constructAst(args []string) rt.Option[*silver.Program] {
	reporter := NewActorReporter(w, "AstGenerationReporter")
	astGen := NewViperAstGenerator(w.logger, reporter, args, w.config.DisablePlugins().Apply())

	ast_option := rt.TryCatch(func() rt.Option[*silver.Program] {
		return astGen.GenerateViperAst(w.file, w.loader)
	}, func(e error) (rt.Option[*silver.Program], bool) {
		switch {
		case isNoSuchFileException(e):
			w.logger.Error(fmt.Sprintf("The file (%s) for which verification has been requested was not found.", w.file))
			w.RegisterTaskEnd2(false)
			panic(ViperFileNotFoundException)
		case isInterruptedException(e) || isClosedByInterruptException(e):
			w.logger.Info(fmt.Sprintf("AstWorker (%s) has been interrupted: %s", w.file, rt.Str(e)))
			w.RegisterTaskEnd2(false)
			panic(AstConstructionInterrupted)
		default:
			reporter.Report(silver.NewExceptionReport(e))
			w.logger.Error(fmt.Sprintf("Creation/Execution of a ViperAstGenerator instance (%s) resulted in %s.", w.file, rt.Str(e)))
			w.RegisterTaskEnd2(false)
			panic(NewServerCrashException(e))
		}
	}, nil)

	w.RegisterTaskEnd2(true)
	if ast_option.IsEmpty() {
		w.logger.Info(fmt.Sprintf("The file (%s) contained syntax errors, type errors, or is simply inconsistent.", w.file))
	}
	return ast_option
}

func (w *AstWorker) Call() rt.Option[*silver.Program] { return w.constructAst(w.args) }

// --- JVM exception classes matched by the workers ---

// isJavaException recognises a translated JVM exception by the class name that starts its toString.
func isJavaException(e error, className string) bool {
	s := e.Error()
	return s == className || strings.HasPrefix(s, className+": ")
}

// isNoSuchFileException matches java.nio.file.NoSuchFileException and the error of a native open.
// java.io.FileNotFoundException is a different class and does not match.
func isNoSuchFileException(e error) bool {
	if pathError, ok := e.(*fs.PathError); ok {
		return errors.Is(pathError.Err, fs.ErrNotExist)
	}
	return isJavaException(e, "java.nio.file.NoSuchFileException")
}

// isInterruptedException also matches context.Canceled, which core.InterruptibleValue reports for an interrupt.
func isInterruptedException(e error) bool {
	return e == context.Canceled || isJavaException(e, "java.lang.InterruptedException")
}
func isClosedByInterruptException(e error) bool {
	return isJavaException(e, "java.nio.channels.ClosedByInterruptException")
}
