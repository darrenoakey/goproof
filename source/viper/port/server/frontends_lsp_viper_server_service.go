// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ViperServerService.scala

package server

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ViperServerService struct {
	ViperCoreServerBase
	executor VerificationExecutionContext
}

func NewViperServerService(config *ViperConfig, executor VerificationExecutionContext) *ViperServerService {
	s := &ViperServerService{executor: executor}
	s.InitSelf(s)
	s.InitViperCoreServer(config, executor)
	return s
}

func (*ViperServerService) Is_DefaultVerificationServerStart() {}

func (s *ViperServerService) Executor() VerificationExecutionContext { return s.executor }

func (s *ViperServerService) Start(active_jobs int) UnitFuture {
	return DefaultVerificationServerStart_Start(s, active_jobs)
}

// ConstructAst has the upstream default localLogger = None.
func (s *ViperServerService) ConstructAst(file string, backend ViperBackendConfig, localLogger rt.Option[*logging.Logger], loader rt.Option[silver.FileLoader]) *AstJobId {
	logger := s.CombineLoggers(localLogger)
	logger.Debug("Requesting ViperServer to start new job...")

	if !Helpers.ValidateViperFile(file) {
		logger.Debug(fmt.Sprintf("file not found: %s", file))
		return NewAstJobId(-1)
	}

	return s.RequestAst(file, backend, localLogger, loader)
}

// VerifyAst has the upstream default localLogger = None.
func (s *ViperServerService) VerifyAst(astJob *AstJobId, file string, backend ViperBackendConfig, localLogger rt.Option[*logging.Logger]) *VerJobId {
	if astJob.Id() < 0 {
		return NewVerJobId(-1)
	}
	logger := s.CombineLoggers(localLogger)

	ver_id := s.VerifyWithAstJob(file, astJob, backend, localLogger)
	if ver_id.Id() >= 0 {
		logger.Info(fmt.Sprintf("Verification process #%d has successfully started.", ver_id.Id()))
	} else {
		logger.Debug("Could not start verification process. " +
			fmt.Sprintf("the maximum number of active verification jobs are currently running (%d).", s.Ver_jobs().MAX_ACTIVE_JOBS()))
	}
	return ver_id
}

// ReformatFile has the upstream default localLogger = None.
func (s *ViperServerService) ReformatFile(file string, localLogger rt.Option[*logging.Logger]) rt.Option[string] {
	logger := s.CombineLoggers(localLogger)
	logger.Debug("Requesting ViperServer to create a reformatted file.")

	ast_generator := NewReformatterAstGenerator(logger, silver.NoopReporter, []string{}, false)
	parse_ast := ast_generator.GenerateViperParseAst(file, rt.None[silver.FileLoader]())
	if p, ok := parse_ast.Unpack(); ok {
		return rt.Some(silver.ReformatPrettyPrinter.ShowProgram(p))
	}
	logger.Error("Failed to generate parse AST for reformatting the program.")
	return rt.None[string]()
}

// StartStreaming has the upstream default localLogger = None.
func (s *ViperServerService) StartStreaming(jid *VerJobId, relayActor_props ActorProps, localLogger rt.Option[*logging.Logger]) rt.Option[UnitFuture] {
	logger := s.CombineLoggers(localLogger)
	logger.Debug("Sending verification request to ViperServer...")
	relay_actor := s.System().ActorOf(relayActor_props)
	// Future[Done] and Future[Unit] are both UnitFuture, so `.map(_ => ())` is the identity.
	return s.StreamMessages(jid, relay_actor, true)
}

// StartStreamingAst has the upstream default localLogger = None.
func (s *ViperServerService) StartStreamingAst(jid *AstJobId, relayActor_props ActorProps, localLogger rt.Option[*logging.Logger]) rt.Option[UnitFuture] {
	logger := s.CombineLoggers(localLogger)
	relay_actor := s.System().ActorOf(relayActor_props)
	logger.Debug(fmt.Sprintf("Sending ast construct request to ViperServer... (%s)", rt.Str(relay_actor)))
	return s.StreamMessages2(jid, relay_actor)
}

// StartStreamingVer has the upstream default localLogger = None.
func (s *ViperServerService) StartStreamingVer(jid *VerJobId, relayActor_props ActorProps, localLogger rt.Option[*logging.Logger]) rt.Option[UnitFuture] {
	logger := s.CombineLoggers(localLogger)
	relay_actor := s.System().ActorOf(relayActor_props)
	logger.Debug(fmt.Sprintf("Sending verification request to ViperServer... (%s)", rt.Str(relay_actor)))
	return s.StreamMessages(jid, relay_actor, false).Map(func(done UnitFuture) UnitFuture {
		return lspUnitResult{lspFutureMap(lspUnitValues{done}, func(struct{}) struct{} {
			logger.Debug("Done verification request to ViperServer...")
			return struct{}{}
		}, s.Executor())}
	})
}

// StopVerification has the upstream default localLogger = None.
func (s *ViperServerService) StopVerification(jid *VerJobId, localLogger rt.Option[*logging.Logger]) JobFuture[bool] {
	logger := s.CombineLoggers(localLogger)
	if handle_future, ok := s.Ver_jobs().LookupJob(jid).Unpack(); ok {
		// the actual interrupt is delegated to `interruptVerification`. Note that the interrupted
		// job's task completes its message queue once it finished tearing down, which discards the
		// job and stops its actors (see `initializeProcess`)
		interrupted := s.InterruptVerification(jid)
		// Free the ver slot so new jobs can be added immediately:
		s.DiscardVerificationJobEagerly(jid)
		// Stop ast construction:
		lspFutureMap(handle_future, func(handle *VerHandle) struct{} {
			handle.Prev_job_id().Foreach(func(astJobId *AstJobId) { s.StopAstConstruction(astJobId, localLogger) })
			return struct{}{}
		}, s.Executor())
		return lspFutureMap(interrupted, func(verResult bool) bool {
			logger.Info(fmt.Sprintf("verification stopped for job #%s", jid.String()))
			return verResult
		}, s.Executor())
	}
	// Did not find a job with this jid.
	logger.Warn(fmt.Sprintf("stopVerification - The verification job #%s does not exist and can thus not be stopped.", jid.String()))
	return lspFutureSuccessful(false)
}

// StopAstConstruction has the upstream default localLogger = None.
func (s *ViperServerService) StopAstConstruction(jid *AstJobId, localLogger rt.Option[*logging.Logger]) {
	lspFutureMap(s.StopOnlyAstConstruction(jid, localLogger), func(found bool) struct{} {
		if found {
			s.DiscardAstJob(jid)
		}
		return struct{}{}
	}, s.Executor())
}

// StopOnlyAstConstruction has the upstream default localLogger = None.
func (s *ViperServerService) StopOnlyAstConstruction(jid *AstJobId, localLogger rt.Option[*logging.Logger]) JobFuture[bool] {
	combinedLogger := s.CombineLoggers(localLogger)
	if handle_future, ok := s.Ast_jobs().LookupJob(jid).Unpack(); ok {
		return lspFutureMap(handle_future, func(handle *AstHandle[rt.Option[*silver.Program]]) bool {
			handle.Job_actor().Tell(StopAstConstruction)
			// the job's actor is stopped as soon as the job's message queue completes (see `initializeProcess`)
			combinedLogger.Info(fmt.Sprintf("ast construction stopped for job #%s", jid.String()))
			return true
		}, s.Executor())
	}
	// Did not find a job with this jid.
	combinedLogger.Warn(fmt.Sprintf("stopVerification - The AST construction job #%s does not exist and can thus not be stopped.", jid.String()))
	return lspFutureSuccessful(false)
}

// IsSupportedType takes a nullable String.
func (s *ViperServerService) IsSupportedType(t *string) bool {
	if t == nil {
		return false
	}
	return strings.ToLower(*t) == "carbon" || strings.ToLower(*t) == "silicon" || strings.ToLower(*t) == "other"
}

func (s *ViperServerService) SupportedTypes() string {
	return "'carbon', 'silicon', 'other'"
}
