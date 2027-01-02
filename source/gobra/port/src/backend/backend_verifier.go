// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/BackendVerifier.scala.
package backend

import (
	"fmt"
	"strings"
	"sync"

	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/util/chopper"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// BackendVerifierTask mirrors `case class Task(program: vpr.Program, backtrack: BackTrackInfo)`.
type BackendVerifierTask struct {
	Program   *silver.Program
	Backtrack reporting.BackTrackInfo
}

// BackendResult mirrors `sealed trait Result`. Success and Failure implement it.
// It includes the view that reporting.BackTranslate matches on.
type BackendResult interface {
	reporting.BackendVerifierResult
	backendResult()
}

// BackendSuccess mirrors `case object Success extends Result`.
type BackendSuccess struct{}

// BackendFailure mirrors `case class Failure(errors: Vector[VerificationError], backtrack: BackTrackInfo) extends Result`.
type BackendFailure struct {
	Errors    []silver.VerificationError
	Backtrack reporting.BackTrackInfo
}

func (BackendSuccess) backendResult() {}
func (BackendFailure) backendResult() {}

// BackTranslationFailure implements reporting.BackendVerifierResult.
func (BackendSuccess) BackTranslationFailure() ([]silver.VerificationError, reporting.BackTrackInfo, bool) {
	return nil, reporting.BackTrackInfo{}, false
}

// BackTranslationFailure implements reporting.BackendVerifierResult.
func (f BackendFailure) BackTranslationFailure() ([]silver.VerificationError, reporting.BackTrackInfo, bool) {
	return f.Errors, f.Backtrack, true
}

// backendEither is the Scala Either[NegativeVerifierResult, VerificationResult] carried by the chopping fold.
type backendEither = util.Either[reporting.NegativeVerifierResult, silver.VerificationResult]

// Verify mirrors `def verify(task, pkgInfo)(config)(implicit executor): IntermediateVerifierResult[Result]`.
func Verify(task BackendVerifierTask, pkgInfo *frontend.PackageInfo, cfg frontend.Config, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[BackendResult] {
	return VerifyWithDispatchObserver(task, pkgInfo, cfg, executor, nil)
}

// VerifyWithDispatchObserver reports planned work and calls that returned a
// native verifier future. It does not inspect results or alter dispatch.
func VerifyWithDispatchObserver(task BackendVerifierTask, pkgInfo *frontend.PackageInfo, cfg frontend.Config, executor util.GobraExecutionContext, observe func(mode string, planned, dispatched int)) reporting.IntermediateVerifierResult[BackendResult] {
    return verifyWithScopedNativeTerminal(task,pkgInfo,cfg,executor,observe,nil)
}

// Actual source selected backend caller supplies its one request-owned
// terminal tracker. The normal returned verification is unchanged; the
// tracker is not a verdict or a ViperServer stream certificate.
func VerifyWithScopedNativeTerminal(task BackendVerifierTask,pkgInfo *frontend.PackageInfo,cfg frontend.Config,executor util.GobraExecutionContext,
    terminal *ScopedBackendTerminalTracker,
) reporting.IntermediateVerifierResult[BackendResult]{
    if terminal==nil||cfg.ScopedGobraProducerJoin()==nil{util.Violation("scoped backend terminal requires actual producer owner")}
    terminal.beginDispatch()
    return verifyWithScopedNativeTerminal(task,pkgInfo,cfg,executor,nil,terminal)
}
func verifyWithScopedNativeTerminal(task BackendVerifierTask,pkgInfo *frontend.PackageInfo,cfg frontend.Config,executor util.GobraExecutionContext,
    observe func(mode string,planned,dispatched int),terminal *ScopedBackendTerminalTracker,
) reporting.IntermediateVerifierResult[BackendResult]{
    reserve:=cfg.ScopedGobraProducerJoin()
    if reserve!=nil {
        release:=reserve()
        if release==nil{util.Violation("scoped backend dispatch producer reservation is incomplete")}
        defer release()
    }
	var exePaths []string

	if cfg.Z3Exe != nil {
		exePaths = append(exePaths, "--z3Exe", *cfg.Z3Exe)
	}

	selected := cfg.BackendOrDefault()
	selectedBackend, err := selectViperBackend(selected)
	if err != nil {
        if terminal!=nil{terminal.finishNoDispatch()}
		return reporting.LeftVerifierResult[BackendResult](reporting.NewFailure([]reporting.VerifierError{reporting.NewConfigError(err.Error())}))
	}
	if cfg.BoogieExe != nil && selected == frontend.BackendCarbon {
		// Scala: (Carbon, Some(boogieExe)) only; the Boogie override is forwarded for direct CARBON alone.
		exePaths = append(exePaths, "--boogieExe", *cfg.BoogieExe)
	}

	vv := selectedBackend.Create(exePaths, cfg, pkgInfo, executor)
	rep := reporting.NewBacktranslatingReporterWithScopedStatsLifetime(cfg.Reporter, task.Backtrack, cfg.TaskName, cfg.NoStreamErrors,
		ConvertVerificationResult, func(result BackendResult) reporting.VerifierResult {
			return reporting.BackTranslate(result, cfg)
		},cfg.ScopedStatsTaskLifetime(),reserve)

	var verificationResults reporting.IntermediateVerifierResult[silver.VerificationResult]
	if !cfg.ShouldChop {
        if terminal!=nil{terminal.plan(vv,1,cfg.HyperMode)}
		if observe != nil {
			observe("direct", 1, 0)
		}
		verificationResults = dispatchWithNativeTerminal(vv,cfg.TaskName,rep,task.Program,executor,terminal)
		if observe != nil {
			observe("direct", 1, 1)
		}
	} else {
		verificationResults = verifyChopped(task, pkgInfo, cfg, vv, rep, executor, observe,reserve,terminal)
	}

	// Scala verificationResults.map(convertVerificationResult(_, task.backtrack))
	result:=reporting.IntermediateVerifierResult[BackendResult]{Value: util.MapFutureWithProducerJoin(executor, verificationResults.Value, func(r backendEither) util.Either[reporting.NegativeVerifierResult, BackendResult] {
		if r.IsLeft {
			return util.Either[reporting.NegativeVerifierResult, BackendResult]{IsLeft: true, Left: r.Left}
		}
		return util.Either[reporting.NegativeVerifierResult, BackendResult]{Right: ConvertVerificationResult(r.Right, task.Backtrack)}
	},reserve)}
    if terminal!=nil{terminal.finishDispatch()}
    return result
}

// Scala synchronizes progress on the BackendVerifier singleton, including across tasks.
var choppedProgressMu sync.Mutex

// verifyChopped starts all chopped verifications without using executor threads to wait for them.
func verifyChopped(task BackendVerifierTask, pkgInfo *frontend.PackageInfo, cfg frontend.Config, vv ViperVerifier, rep silver.Reporter, executor util.GobraExecutionContext, observe func(string, int, int),reserve func()func(),terminal *ScopedBackendTerminalTracker) reporting.IntermediateVerifierResult[silver.VerificationResult] {
	programs := chopper.ComputeChoppedPrograms(task.Program, task.Backtrack, pkgInfo, cfg)
	num := len(programs)
    if terminal!=nil{terminal.plan(vv,num,cfg.HyperMode)}
	if observe != nil {
		observe("chopped", num, 0)
	}

	// Future.traverse (BackendVerifier.scala:66-72). Scala 2.13.18 folds the futures with zipWith, which fails fast:
	// the first future to fail, in order of completion, fails the traversal without waiting for the others. The
	// successful results are collected in input order, irrespective of the order of completion.
	partialVerificationResults := util.NewFuture[[]backendEither]()
	results := make([]backendEither, num)
	if num == 0 {
		partialVerificationResults.Complete(util.FutureValue[[]backendEither]{Result: results})
	}
	remaining := num
	var resultsMu sync.Mutex
	settle := func(idx int, value util.FutureValue[backendEither]) {
		if value.Failure != nil {
			partialVerificationResults.Complete(util.FutureValue[[]backendEither]{Failure: value.Failure})
			return
		}
		resultsMu.Lock()
		results[idx] = value.Result
		remaining--
		done := remaining == 0
		resultsMu.Unlock()
		if done {
			partialVerificationResults.Complete(util.FutureValue[[]backendEither]{Result: results})
		}
	}

	counter := 0 // verification progress counter
	for idx, program := range programs {
		programID := fmt.Sprintf("%s_%d", cfg.TaskName, idx)
		result := dispatchWithNativeTerminal(vv,programID,rep,program,executor,terminal).Value
		if observe != nil {
			observe("chopped", num, idx+1)
		}
		// Scala andThen (BackendVerifier.scala:68-71): the callback runs on the executor for a success and for a
		// failure. A goroutine, not an executor thread, waits for the backend future.
		util.StartJoinedTaskProducer(reserve,func() {
			value := awaitVerification(result)
			defer func() {
				// If the executor rejects the callback, Scala fails the andThen future with the rejection.
				if rejected := recover(); rejected != nil {
					settle(idx, util.FutureValue[backendEither]{Failure: rejected})
				}
			}()
			util.SubmitJoinedTaskProducer(executor,reserve,func() {
				reportChoppedProgress(cfg.Reporter, executor, &counter, num, idx)
				settle(idx, value)
			})
		})
	}

	// BackendVerifier.scala:74-84
	return reporting.IntermediateVerifierResult[silver.VerificationResult]{Value: util.MapFutureWithProducerJoin(executor, partialVerificationResults, func(partialRes []backendEither) backendEither {
		acc := backendEither{Right: silver.Success}
		for _, res := range partialRes {
			acc = mergeChopped(acc, res)
		}
		return acc
	},reserve)}
}

func awaitVerification(future *util.Future[backendEither]) (value util.FutureValue[backendEither]) {
	defer func() {
		if failure := recover(); failure != nil {
			value.Failure = failure
		}
	}()
	value.Result = future.Await()
	return value
}

// Scala Future.andThen reports exceptions from the callback without changing the source result.
func reportChoppedProgress(reporter reporting.GobraReporter, executor util.GobraExecutionContext, counter *int, num, idx int) {
	defer func() {
		if failure := recover(); failure != nil {
			if err, ok := failure.(error); ok {
				executor.ReportFailure(err)
			} else {
				executor.ReportFailure(fmt.Errorf("%v", failure))
			}
		}
	}()
	choppedProgressMu.Lock()
	defer choppedProgressMu.Unlock()
	(*counter)++
	reporter.Report(reporting.NewChoppedProgressMessage(*counter, num, idx))
}

// mergeChopped is the foldLeft step of the Scala chopping merge. The cases are, in order:
//
//	(Right(Success), res)                 => res
//	(Right(Failure l), Right(Success))    => Right(Failure l)
//	(Right(Failure l), Right(Failure r))  => Right(Failure(l ++ r))
//	(Left(err), _)                        => Left(err)
//	(Right(_), Left(err))                 => Left(err)
//
// The accumulator is only Right(Success) or Right(Failure) or Left until a Left is seen.
func mergeChopped(acc, res backendEither) backendEither {
	if acc.IsLeft {
		return acc
	}
	if acc.Right == silver.Success {
		return res
	}
	if res.IsLeft {
		return res
	}
	if res.Right == silver.Success {
		return acc
	}
	l := acc.Right.(*silver.Failure).Errors()
	r := res.Right.(*silver.Failure).Errors()
	return backendEither{Right: silver.NewFailure(rt.Concat(l, r))}
}

// ConvertVerificationResult converts a Viper VerificationResult into a Gobra Result using the backtracking info.
// Scala: `case silver.verifier.Success => Success`; failures are split into verification errors and abstract
// errors, and any abstract error is reported as an exception (checkAbstractViperErrors).
func ConvertVerificationResult(result silver.VerificationResult, backTrackInfo reporting.BackTrackInfo) BackendResult {
	if result == silver.Success {
		return BackendSuccess{}
	}
	errs := result.(*silver.Failure).Errors()
	var verificationErrors []silver.VerificationError
	var otherErrors []silver.AbstractError
	for _, e := range errs {
		if ve, ok := e.(silver.VerificationError); ok {
			verificationErrors = append(verificationErrors, ve)
		} else {
			otherErrors = append(otherErrors, e)
		}
	}

	checkAbstractViperErrors(otherErrors)

	return BackendFailure{Errors: verificationErrors, Backtrack: backTrackInfo}
}

// checkAbstractViperErrors mirrors the elidable Scala check (BackendVerifier.scala:107-117), which throws a
// java.lang.IllegalStateException.
func checkAbstractViperErrors(errors []silver.AbstractError) {
	if len(errors) == 0 {
		return
	}
	messages := []string{"Found non-verification-failures"}
	for _, e := range errors {
		messages = append(messages, e.ReadableMessage())
	}
	panic(rt.NewIllegalStateException(strings.Join(messages, "\n")))
}
