// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/Silicon.scala.
package backend

import (
	"fmt"
	"os"
	"strings"
	"time"

	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	vpr "gobra-direct/viper/silver"
)

// Silicon mirrors class Silicon(commandLineArguments: Seq[String]) extends ViperVerifier.
type Silicon struct {
	commandLineArguments []string
    sourceDirect *sourceDirectGobraSiliconOwner
}

var _ ViperVerifier = (*Silicon)(nil)

// NewSilicon constructs a Silicon verifier over the Silicon command-line arguments.
func NewSilicon(commandLineArguments []string) *Silicon {
	return &Silicon{commandLineArguments: append([]string(nil), commandLineArguments...)}
}

// Verify runs Silicon asynchronously and reports the overall outcome (Silicon.scala:23-50).
func (s *Silicon) Verify(programID string, rep vpr.Reporter, program *vpr.Program, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[vpr.VerificationResult] {
    return s.verifyWithNativeTerminal(programID,rep,program,executor,nil)
}
func (s *Silicon) verifyWithNativeTerminal(programID string,rep vpr.Reporter,program *vpr.Program,executor util.GobraExecutionContext,
    invocation *scopedNativeBackendInvocation,
) reporting.IntermediateVerifierResult[vpr.VerificationResult]{
    if s!=nil && s.sourceDirect!=nil{util.Violation("actual source Silicon Future owner required")}
    if invocation!=nil&&!invocation.matches(s,programID,program,rep){
        util.Violation("scoped native Silicon invocation owner differs")
    }
	return verificationFutureWithProducerJoin(executor,scopedDirectBackendProducerJoin(rep),func() backendEither {
        var siliconApi *silicon.SiliconFrontendAPI
        if invocation!=nil{siliconApi=silicon.NewScopedSiliconFrontendAPI(rep)}else{siliconApi=silicon.NewSiliconFrontendAPI(rep)}
        if invocation!=nil{invocation.bindAPI(siliconApi)}

		startTime := time.Now().UnixMilli()
		return rt.TryCatch(func() backendEither {
			siliconApi.Initialize(s.commandLineArguments)
			result := siliconApi.Verify(program)
			siliconApi.Stop()

			switch f := result.(type) {
			case *vpr.SuccessT:
				rep.Report(vpr.NewOverallSuccessMessage(siliconApi.Verifier().Name(), time.Now().UnixMilli()-startTime))
			case *vpr.Failure:
				rep.Report(vpr.NewOverallFailureMessage(siliconApi.Verifier().Name(), time.Now().UnixMilli()-startTime, f))
			default:
				panic(rt.NewMatchError(result))
			}

            // Actual source overall result report has returned, after
            // Verify and Stop of this exact API. Record only the narrow
            // observed native task/pool terminal; failure or unknown
            // observation stays unresolved without another stop.
            if invocation!=nil{invocation.observeTerminal(siliconApi)}
			return backendEither{Right: result}
		}, func(e error) (backendEither, bool) {
			// Silicon.scala:44-45. The linked libz3 cannot raise this error itself: if that library is missing, the
			// process does not start.
			if !isUnsatisfiedLinkError(e) {
				return backendEither{}, false // Silicon.scala:46-47 rethrows
			}
			fmt.Fprintln(os.Stderr, "Couldn't find Z3 java API. No libz3java in java.library.path")
			return backendEither{Right: vpr.NewFailure(nil)}, true
		}, nil)
	})
}

// isUnsatisfiedLinkError matches java.lang.UnsatisfiedLinkError by the class name in its string form.
func isUnsatisfiedLinkError(e error) bool {
	const className = "java.lang.UnsatisfiedLinkError"
	s := e.Error()
	return s == className || strings.HasPrefix(s, className+": ")
}

// verificationFuture mirrors EitherT.fromEither(Future { body }) in Silicon.scala:26 and Carbon.scala:27. An exception
// in body fails the future. So does an executor that rejects the task: Future.apply does not throw to its caller.
func verificationFuture(executor util.GobraExecutionContext, body func() backendEither) reporting.IntermediateVerifierResult[vpr.VerificationResult] {
    return verificationFutureWithProducerJoin(executor,nil,body)
}

// The actual backtranslating reporter retains the selected Gobra producer
// tree. Ordinary or non-BacktranslatingReporter callers have nil reserve.
// This does not observe internal Silicon task/stop or server stream work.
func scopedDirectBackendProducerJoin(rep vpr.Reporter) func()func() {
    if reporter,ok:=rep.(*reporting.BacktranslatingReporter);ok{
        return reporter.ScopedGobraProducerJoin()
    }
    return nil
}
func verificationFutureWithProducerJoin(executor util.GobraExecutionContext,reserve func()func(),body func() backendEither) (result reporting.IntermediateVerifierResult[vpr.VerificationResult]) {
	fut := util.NewFuture[backendEither]()
	result.Value = fut
	failOnPanic := func() {
		if failure := recover(); failure != nil {
			fut.Complete(util.FutureValue[backendEither]{Failure: failure})
		}
	}
	defer failOnPanic()
	util.SubmitJoinedTaskProducer(executor,reserve,func() {
		defer failOnPanic()
		fut.Complete(util.FutureValue[backendEither]{Result: body()})
	})
	return result
}
