//go:build gobra_full_backends || gobra_silicon_server

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/ViperServer.scala.
//
// Requires the matching ViperServer profile. This adapter uses the native in-process
// ViperCoreServer; Carbon availability is selected independently.
package backend

import (
	"fmt"

	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server"
	"gobra-direct/viper/server/core"
	"gobra-direct/viper/silver"
)

// GlueActor mirrors `class GlueActor(reporter: Reporter, verificationPromise: Promise[VerificationResult]) extends Actor`.
type GlueActor struct {
	rep     silver.Reporter
	promise *util.Future[silver.VerificationResult]
}

// NewGlueActor constructs a GlueActor forwarding messages to rep and completing promise.
func NewGlueActor(rep silver.Reporter, promise *util.Future[silver.VerificationResult]) *GlueActor {
	return &GlueActor{rep: rep, promise: promise}
}

// trySuccess mirrors Promise.trySuccess.
func (a *GlueActor) trySuccess(v silver.VerificationResult) {
	a.promise.Complete(util.FutureValue[silver.VerificationResult]{Result: v})
}

// tryFailure mirrors Promise.tryFailure.
func (a *GlueActor) tryFailure(e any) {
	a.promise.Complete(util.FutureValue[silver.VerificationResult]{Failure: e})
}

var _ core.Actor = (*GlueActor)(nil)

// Receive mirrors the Actor receive partial function. It returns false for a message that function does not handle.
func (a *GlueActor) Receive(_ core.ActorContext, msg any) bool {
	switch m := msg.(type) {
	case silver.Message:
		func() {
			defer func() {
				if e := recover(); e != nil {
					a.tryFailure(e)
				}
			}()
			a.rep.Report(m)

			switch mm := m.(type) {
			case *silver.OverallFailureMessage:
				a.trySuccess(mm.Result())
			case *silver.OverallSuccessMessage:
				a.trySuccess(silver.Success)
			case *silver.ExceptionReport:
				a.tryFailure(mm.E())
			}
		}()

	case *core.StatusSuccessT:
		// ViperServer.scala:43-48: this message is the last one to be received; if no overall message was received, the promise fails.
		// The failure is ignored if the promise has already been completed:
		a.tryFailure(rt.NewRuntimeException("no overall success or failure message has been received"))

	case *core.StatusFailure:
		a.tryFailure(m.Cause())

	case error:
		a.tryFailure(m)

	default:
		return false
	}
	return true
}

// ViperVerifierConfig mirrors trait ViperVerifierConfig { val partialCommandLine: List[String] }.
type ViperVerifierConfig interface {
	PartialCommandLine() []string
}

// ViperServerWithSiliconConfig mirrors trait ViperServerWithSilicon extends ViperVerifierConfig.
type ViperServerWithSiliconConfig interface {
	ViperVerifierConfig
	isViperServerWithSilicon()
}

// ViperServerWithCarbonConfig mirrors trait ViperServerWithCarbon extends ViperVerifierConfig.
type ViperServerWithCarbonConfig interface {
	ViperVerifierConfig
	isViperServerWithCarbon()
}

// ConfigWithSilicon mirrors `case class ConfigWithSilicon(partialCommandLine: List[String])`.
type ConfigWithSilicon struct{ partialCommandLine []string }

// ConfigWithCarbon mirrors `case class ConfigWithCarbon(partialCommandLine: List[String])`.
type ConfigWithCarbon struct{ partialCommandLine []string }

func (c ConfigWithSilicon) PartialCommandLine() []string {
	return append([]string(nil), c.partialCommandLine...)
}
func (c ConfigWithCarbon) PartialCommandLine() []string {
	return append([]string(nil), c.partialCommandLine...)
}
func (ConfigWithSilicon) isViperServerWithSilicon() {}
func (ConfigWithCarbon) isViperServerWithCarbon()   {}

// NewConfigWithSilicon constructs ConfigWithSilicon (Scala companion apply).
func NewConfigWithSilicon(partialCommandLine []string) ViperServerWithSiliconConfig {
	return ConfigWithSilicon{partialCommandLine: append([]string(nil), partialCommandLine...)}
}

// NewConfigWithCarbon constructs ConfigWithCarbon (Scala companion apply).
func NewConfigWithCarbon(partialCommandLine []string) ViperServerWithCarbonConfig {
	return ConfigWithCarbon{partialCommandLine: append([]string(nil), partialCommandLine...)}
}

type emptyConfigWithSilicon struct{ ConfigWithSilicon }
type emptyConfigWithCarbon struct{ ConfigWithCarbon }

// EmptyConfigWithSilicon and EmptyConfigWithCarbon are the empty server configurations.
var (
	EmptyConfigWithSilicon ViperServerWithSiliconConfig = emptyConfigWithSilicon{}
	EmptyConfigWithCarbon  ViperServerWithCarbonConfig  = emptyConfigWithCarbon{}
)

// ViperServer mirrors `class ViperServer(server, backendConfig, abortSignal)(implicit executor) extends ViperVerifier`.
type ViperServer struct {
	server        server.ViperCoreServer
	backendConfig ViperVerifierConfig
	abortSignal   *util.AbortSignal
	executor      core.VerificationExecutionContext
}

// NewViperServer constructs a ViperServer over an existing core server.
func NewViperServer(coreServer server.ViperCoreServer, backendConfig ViperVerifierConfig, abortSignal *util.AbortSignal, executor core.VerificationExecutionContext) *ViperServer {
	return &ViperServer{server: coreServer, backendConfig: backendConfig, abortSignal: abortSignal, executor: executor}
}

// Verify runs the verification job on the core server and streams its messages to reporter.
func (s *ViperServer) Verify(programID string, rep silver.Reporter, program *silver.Program, _ util.GobraExecutionContext) reporting.IntermediateVerifierResult[silver.VerificationResult] {
	// convert ViperVerifierConfig to ViperBackendConfig:
	if !s.server.IsRunning() {
		// Scala Await.ready(server.start(), Duration.Inf): waits, without rethrowing a failure.
		<-s.server.Start2().Done()
	}

	var serverConfig server.ViperBackendConfig
	switch s.backendConfig.(type) {
	case ViperServerWithSiliconConfig:
		serverConfig = server.NewSiliconConfig(s.backendConfig.PartialCommandLine())
	case ViperServerWithCarbonConfig:
		serverConfig = server.NewCarbonConfig(s.backendConfig.PartialCommandLine())
	default:
		// Scala: case c => throw ViperServerBackendNotFoundException(s"unknown backend config $c")
		panic(server.NewViperServerBackendNotFoundException("unknown backend config " + rt.Str(s.backendConfig)))
	}
	if s.abortSignal.IsAborted() {
		// the verification has been aborted before this backend verification was submitted:
		return reporting.LeftVerifierResult[silver.VerificationResult](reporting.Aborted)
	}
	handle := s.server.Verify(programID, serverConfig, program, rt.None[*logging.Logger]())
	if handle.Id() < 0 {
		// the server rejected the job, e.g. because the maximum number of concurrently active jobs has been reached.
		// Fail fast: there is no job whose messages could be streamed.
		failed := util.NewFuture[util.Either[reporting.NegativeVerifierResult, silver.VerificationResult]]()
		failed.Complete(util.FutureValue[util.Either[reporting.NegativeVerifierResult, silver.VerificationResult]]{
			Failure: rt.NewRuntimeException(fmt.Sprintf("ViperServer rejected the verification job for %s, e.g. because the maximum number of active jobs has been reached", programID)),
		})
		return util.EitherT[reporting.NegativeVerifierResult, silver.VerificationResult]{Value: failed}
	}
	// we have to create our own GlueActor and replicate parts of ViperCoreServerUtils.getResultsFuture because we do
	// not only need to return a future but also forward all messages to the reporter
	promise := util.NewFuture[silver.VerificationResult]()
	actor := s.executor.ActorSystem().ActorOf(core.ActorProps{Create: func() core.Actor {
		return NewGlueActor(rep, promise)
	}})
	// We do not perform an AST job before verification. Thus, we pass "false" as the value of include_ast.
	streamed := s.server.StreamMessages(handle, actor, false)
	if streamed.IsEmpty() {
		// the job is unknown to the server, i.e. it completed and was cleaned up between Verify and StreamMessages.
		// Without an attached stream, the promise would never complete:
		promise.Complete(util.FutureValue[silver.VerificationResult]{
			Failure: rt.NewRuntimeException(fmt.Sprintf("the verification job for %s completed before its messages could be streamed", programID)),
		})
	}
	// interrupt this backend verification as soon as the verification is aborted. The listener is registered only
	// after the message stream has been attached. The listener runs immediately if already aborted:
	s.abortSignal.OnAbort(func() { s.server.InterruptVerification(handle) })
	// Scala EitherT.rightT(promise.future): non-blocking; the Either wraps the promise's eventual value.
	wrapped := util.MapFuture(s.executor, promise, func(v silver.VerificationResult) util.Either[reporting.NegativeVerifierResult, silver.VerificationResult] {
		return util.Either[reporting.NegativeVerifierResult, silver.VerificationResult]{Right: v}
	})
	return util.EitherT[reporting.NegativeVerifierResult, silver.VerificationResult]{Value: wrapped}
}
