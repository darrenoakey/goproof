// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/ViperCoreServer.scala

package server

import (
	"fmt"
	"time"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

// ViperCoreServer is the abstract class; its type member AST is *silver.Program.
type ViperCoreServer interface {
	VerificationServer[*silver.Program, silver.Message]
	ViperPost
	Is_ViperCoreServer()

	Config() *ViperConfig
	GlobalLogger() *logging.Logger
	GetGlobalLogger(config *ViperConfig) *logging.Logger
	CombineLoggers(localLogger rt.Option[*logging.Logger]) *logging.Logger
	Start2() UnitFuture
	RequestAst(file string, backend_config ViperBackendConfig, localLogger rt.Option[*logging.Logger], loader rt.Option[silver.FileLoader]) *AstJobId
	VerifyWithAstJob(programId string, ast_id *AstJobId, backend_config ViperBackendConfig, localLogger rt.Option[*logging.Logger]) *VerJobId
	Verify(programId string, backend_config ViperBackendConfig, program *silver.Program, localLogger rt.Option[*logging.Logger]) *VerJobId
	FlushCache(localLogger rt.Option[*logging.Logger]) bool
	FlushCachePartially(backendAndFilePath rt.Option[rt.Tuple2[string, string]], localLogger rt.Option[*logging.Logger]) bool
}

type ViperCoreServerBase struct {
	VerificationServerBase[*silver.Program, silver.Message]
	ViperPostBase
	config *ViperConfig
	askTimeout rt.Lazy[time.Duration]
	globalLogger *logging.Logger
}

// InitViperCoreServer runs the class body; InitSelf must have been called before.
func (b *ViperCoreServerBase) InitViperCoreServer(config *ViperConfig, executor VerificationExecutionContext) {
	b.config = config
	b.InitVerificationServer(b.coreSelf(), executor)
	b.globalLogger = b.coreSelf().GetGlobalLogger(config)
}
func (b *ViperCoreServerBase) coreSelf() ViperCoreServer { return b.Self().(ViperCoreServer) }

func (*ViperCoreServerBase) Is_ViperCoreServer() {}
func (b *ViperCoreServerBase) Config() *ViperConfig { return b.config }

// --- VCS : Configuration ---

func (b *ViperCoreServerBase) AskTimeout() time.Duration {
	return b.askTimeout.Get(func() time.Duration {
		return time.Duration(b.config.ActorCommunicationTimeout().Apply()) * time.Millisecond
	})
}

// GlobalLogger is the global logger that should be used for the server's entire lifetime. Log messages are reported to
// the global logger as well as local one (if they exist).
func (b *ViperCoreServerBase) GlobalLogger() *logging.Logger { return b.globalLogger }

// GetGlobalLogger allows subclasses to return their own global logger.
func (*ViperCoreServerBase) GetGlobalLogger(config *ViperConfig) *logging.Logger {
	logger := silver.ViperLoggerObj.Apply("ViperServerLogger", config.GetLogFileWithGuarantee(), config.LogLevel().Apply())
	defaultMarker := ""
	if !config.LogFile().IsSupplied() {
		defaultMarker = "(default) "
	}
	fmt.Println(fmt.Sprintf("Writing [level:%s] logs into ", config.LogLevel().Apply()) +
		fmt.Sprintf("%sjournal: %s", defaultMarker, logger.File().Get()))
	return logger.Get()
}

func (b *ViperCoreServerBase) CombineLoggers(localLogger rt.Option[*logging.Logger]) *logging.Logger {
	if ll, ok := localLogger.Unpack(); ok {
		return MultiLoggerObj.Apply("Combined logger for ViperCoreServer", []*logging.Logger{b.coreSelf().GlobalLogger(), ll}).Get()
	}
	return b.coreSelf().GlobalLogger()
}

// Start2 configures an instance of ViperCoreServer.
//
// This function must be called before any other. Calling any other function before this one
// will result in an IllegalStateException.
func (b *ViperCoreServerBase) Start2() UnitFuture {
	self := b.coreSelf()
	ViperCache.Initialize(self.GlobalLogger(), b.config.BackendSpecificCache().Apply(), b.config.CacheFile().ToOption())
	return unitFutureMap(self.Executor().Execute, self.Start(b.config.MaximumActiveJobs().Apply()), func() {
		self.GlobalLogger().Info("ViperCoreServer has started.")
	})
}

// RequestAst has the original defaults localLogger = None and loader = None.
func (b *ViperCoreServerBase) RequestAst(file string, backend_config ViperBackendConfig, localLogger rt.Option[*logging.Logger], loader rt.Option[silver.FileLoader]) *AstJobId {
	self := b.coreSelf()
	rt.Require(b.config != nil, nil)
	logger := self.CombineLoggers(localLogger)
	args := backend_config.ToList()
	task_backend := NewAstWorker(file, args, logger, b.config, loader, self.Executor())
	ast_id := self.InitializeAstConstruction(task_backend)

	if ast_id.Id() >= 0 {
		logger.Info(fmt.Sprintf("AST process #%d has successfully started.", ast_id.Id()))
	} else {
		logger.Error("Could not start AST process. " +
			fmt.Sprintf("The maximum number of active AST jobs are currently running (%d).", self.Ver_jobs().MAX_ACTIVE_JOBS()))
	}
	return ast_id
}

// VerifyWithAstJob has the original default localLogger = None.
func (b *ViperCoreServerBase) VerifyWithAstJob(programId string, ast_id *AstJobId, backend_config ViperBackendConfig, localLogger rt.Option[*logging.Logger]) *VerJobId {
	self := b.coreSelf()
	logger := self.CombineLoggers(localLogger)

	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of VerificationServer already stopped"))
	}
	rt.Require(backend_config != nil, nil)

	args := backend_config.ToList()

	handle_future, ok := self.Ast_jobs().LookupJob(ast_id).Unpack()
	if !ok {
		logger.Error(fmt.Sprintf("Could not start verification process for non-existent %s", ast_id))
		return NewVerJobId(-1)
	}
	type task = MessageStreamingTask[struct{}, silver.Message]
	onExecutor := self.Executor().Execute
	task_backend_maybe_fut := jobFutureFlatMap(onExecutor, handle_future, func(handle *AstHandle[rt.Option[*silver.Program]]) JobFuture[rt.Option[task]] {
		program_maybe_fut := handle.Artifact()
		worker_maybe_fut := jobFutureMap(onExecutor, program_maybe_fut, func(program_maybe rt.Option[*silver.Program]) rt.Option[task] {
			if program, ok := program_maybe.Unpack(); ok {
				return rt.Some[task](NewVerificationWorker(args, programId, program, logger, b.config, self.Executor()))
			}
			return rt.None[task]()
		})
		return jobFutureRecover(onExecutor, worker_maybe_fut, func(e error) (rt.Option[task], bool) {
			logger.Error(fmt.Sprintf("### An exception has occurred while constructing Viper AST: %s", rt.Str(e)))
			panic(e)
		})
	})

	return self.InitializeVerificationProcess(task_backend_maybe_fut, rt.Some(ast_id))
}

// Verify verifies a Viper AST using the specified backend.
//
// Expects a non-null backend config and Viper AST.
// It has the original default localLogger = None.
func (b *ViperCoreServerBase) Verify(programId string, backend_config ViperBackendConfig, program *silver.Program, localLogger rt.Option[*logging.Logger]) *VerJobId {
	self := b.coreSelf()
	rt.Require(program != nil && backend_config != nil, nil)

	logger := self.CombineLoggers(localLogger)

	args := backend_config.ToList()
	task_backend := NewVerificationWorker(args, programId, program, logger, b.config, self.Executor())
	ver_id := self.InitializeVerificationProcess(
		jobFutureSuccessful(rt.Some[MessageStreamingTask[struct{}, silver.Message]](task_backend)), rt.None[*AstJobId]())

	if ver_id.Id() >= 0 {
		logger.Info(fmt.Sprintf("Verification process #%d has successfully started.", ver_id.Id()))
	} else {
		logger.Error("Could not start verification process. " +
			fmt.Sprintf("The maximum number of active verification jobs are currently running (%d).", self.Ver_jobs().MAX_ACTIVE_JOBS()))
	}
	return ver_id
}

func (b *ViperCoreServerBase) StreamMessages(jid *VerJobId, clientActor ActorRef, include_ast bool) rt.Option[UnitFuture] {
	b.coreSelf().GlobalLogger().Info(fmt.Sprintf("Streaming results for job #%d.", jid.Id()))
	return b.VerificationServerBase.StreamMessages(jid, clientActor, include_ast)
}
func (b *ViperCoreServerBase) StreamMessages2(jid *AstJobId, clientActor ActorRef) rt.Option[UnitFuture] {
	b.coreSelf().GlobalLogger().Info(fmt.Sprintf("Streaming results for job #%d.", jid.Id()))
	return b.VerificationServerBase.StreamMessages2(jid, clientActor)
}

// FlushCache has the original default localLogger = None.
func (b *ViperCoreServerBase) FlushCache(localLogger rt.Option[*logging.Logger]) bool {
	self := b.coreSelf()
	logger := self.CombineLoggers(localLogger)
	if !self.IsRunning() {
		panic(rt.NewIllegalStateException("Instance of ViperCoreServer already stopped"))
	}
	res := ViperCache.ResetCache()
	logger.Info("The cache has been flushed.")
	return res
}

// FlushCachePartially flushes only the cache for the particular file if a file path is provided.
// It has the original default localLogger = None.
func (b *ViperCoreServerBase) FlushCachePartially(backendAndFilePath rt.Option[rt.Tuple2[string, string]], localLogger rt.Option[*logging.Logger]) bool {
	self := b.coreSelf()
	logger := self.CombineLoggers(localLogger)
	if pair, ok := backendAndFilePath.Unpack(); ok {
		backend, file := pair.F1, pair.F2
		logger.Info(fmt.Sprintf("Requesting ViperServer to flush the cache for backend %s and file %s...", backend, file))
		flushed_file_opt := ViperCache.ForgetFile2(backend, file)

		if flushed_file_opt.IsDefined() {
			logger.Debug(fmt.Sprintf("ViperServer has confirmed that the cache for backend %s and file %s has been flushed.", backend, file))
		} else {
			logger.Debug(fmt.Sprintf("Error while requesting ViperServer to flush the cache for backend %s and %s: not found.", backend, file))
		}
		return flushed_file_opt.IsDefined()
	}
	logger.Info("Flush entire cache...")
	return self.FlushCache(localLogger)
}

func (b *ViperCoreServerBase) Stop() JobFuture[[]string] {
	b.coreSelf().GlobalLogger().Info("Stopping ViperCoreServer")
	return b.VerificationServerBase.Stop()
}

// --- scala.concurrent.Future operations on UnitFuture ---

// unitFutureMap is Future.map with a function that returns Done or Unit.
func unitFutureMap(run func(func()), f UnitFuture, fn func()) UnitFuture {
	u := core.NewUnitPromise()
	core.UnitFutureOnComplete(run, f, func(failure any) {
		if failure != nil {
			u.TryComplete(rt.AsError(failure))
			return
		}
		_, thrown := rt.Try(func() struct{} { fn(); return struct{}{} })
		u.TryComplete(thrown)
	})
	return u
}

// unitFutureFlatMapTo is Future.flatMap from a Future[Done] or Future[Unit] to a Future[T].
func unitFutureFlatMapTo[T any](run func(func()), f UnitFuture, fn func() JobFuture[T]) JobFuture[T] {
	p := core.NewPromise[T]()
	core.UnitFutureOnComplete(run, f, func(failure any) {
		var zero T
		if failure != nil {
			p.TryComplete(zero, rt.AsError(failure))
			return
		}
		next, thrown := rt.Try(fn)
		if thrown != nil {
			p.TryComplete(zero, thrown)
			return
		}
		p.CompleteWith(next)
	})
	return p
}
