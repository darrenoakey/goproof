// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/package.scala

package silicon

import (
	"errors"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// ReportingPkgT holds the members of package object reporting.
type ReportingPkgT struct{ _ byte }

var ReportingPkg = &ReportingPkgT{}

// reportingExecutionException stands for java.util.concurrent.ExecutionException.
// The Future counterparts (Future.get) wrap the exception of a failed task in it.
type reportingExecutionException struct {
	rt.Throwable
}

// UnwrapExecutionExceptions extracts the root exception that has been wrapped in one or more `ExecutionException`s.
func (*ReportingPkgT) UnwrapExecutionExceptions(exception error) error {
	var cause error = exception

	for {
		cause = errors.Unwrap(cause)
		if _, ok := cause.(*reportingExecutionException); !ok {
			break
		}
	}

	return cause
}

func (p *ReportingPkgT) ExceptionToViperError(exception error) rt.Either[error, rt.Tuple2[error, *silver.Failure]] {
	var cause error = exception
	if ee, ok := exception.(*reportingExecutionException); ok {
		cause = p.UnwrapExecutionExceptions(ee)
	}

	switch ex := cause.(type) {
	case SiliconException:
		return rt.Right[error, rt.Tuple2[error, *silver.Failure]](
			rt.T2[error, *silver.Failure](ex, silver.NewFailure([]silver.AbstractError{ex.AsViperError()})))
	case *rt.AssertionError, *rt.NotImplementedError:
		// case error: Error => Left(error). These two extend java.lang.Error, not Exception, so that they have to be
		// told apart before the general case.
		return rt.Left[error, rt.Tuple2[error, *silver.Failure]](cause)
	case error:
		return rt.Right[error, rt.Tuple2[error, *silver.Failure]](
			rt.T2[error, *silver.Failure](ex, silver.NewFailure([]silver.AbstractError{silver.NewAbortedExceptionally(ex)})))
	default:
		panic(rt.NewMatchError(cause))
	}
}

// NoClassDefFoundErrorMessage is the message shown when a NoClassDefFoundError occurs.
func (*ReportingPkgT) NoClassDefFoundErrorMessage() string {
	return "A NoClassDefFoundError occurred (see below). As an attempt of solving this " +
		"problem, please delete the file 'silicon_classpath.txt' (should be in Silicon's " +
		"home directory), recompile Silicon (if possible) and then execute Silicon again."
}

func (*ReportingPkgT) ConvertToViperResult(result VerificationResult) silver.VerificationResult {
	switch r := result.(type) {
	case *Success, *Unreachable:
		return silver.Success
	case *Failure:
		return silver.NewFailure([]silver.AbstractError{r.Message()})
	default:
		panic(rt.NewMatchError(result))
	}
}

func (p *ReportingPkgT) ConvertToViperResults(results []VerificationResult) []silver.VerificationResult {
	out := make([]silver.VerificationResult, 0, len(results))
	for _, r := range results {
		out = append(out, p.ConvertToViperResult(r))
	}
	return out
}

func (p *ReportingPkgT) CondenseToViperResult(results []VerificationResult) silver.VerificationResult {
	var errs []silver.AbstractError
	for _, r := range p.ConvertToViperResults(results) {
		if f, ok := r.(*silver.Failure); ok {
			errs = append(errs, f.Errors()...)
		}
	}
	if len(errs) == 0 {
		return silver.Success
	}
	return silver.NewFailure(errs)
}
