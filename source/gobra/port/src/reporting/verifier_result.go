// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/VerifierResult.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package reporting

import (
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// VerifierResult is a final outcome of the Gobra pipeline.
type VerifierResult interface{ verifierResult() }

// NegativeVerifierResult ends the pipeline without a successful result.
type NegativeVerifierResult interface {
	VerifierResult
	negativeVerifierResult()
}
type success struct{}
type aborted struct{}
type skipped struct{}

func (success) verifierResult()         {}
func (aborted) verifierResult()         {}
func (skipped) verifierResult()         {}
func (aborted) negativeVerifierResult() {}
func (skipped) negativeVerifierResult() {}

var (
	Success VerifierResult         = success{}
	Aborted NegativeVerifierResult = aborted{}
	Skipped NegativeVerifierResult = skipped{}
)

// Failure contains the nonempty vector of reported verifier errors.
type Failure struct{ errors []VerifierError }

// NewFailure creates a failure with an isolated copy of the errors.
func NewFailure(errors []VerifierError) Failure {
	rt.Require(len(errors) != 0, func() string { return "got empty list during construction of VerifierResult.Failure" })
	return Failure{errors: append([]VerifierError(nil), errors...)}
}
func (Failure) verifierResult()           {}
func (Failure) negativeVerifierResult()   {}
func (f Failure) Errors() []VerifierError { return append([]VerifierError(nil), f.errors...) }

// IntermediateVerifierResult either short-circuits the pipeline (left) or
// carries the output of the current step to the next step (right).
type IntermediateVerifierResult[R any] = util.EitherT[NegativeVerifierResult, R]

func LeftVerifierResult[R any](l NegativeVerifierResult) IntermediateVerifierResult[R] {
	return util.LeftEitherT[NegativeVerifierResult, R](l)
}
func RightVerifierResult[R any](r R) IntermediateVerifierResult[R] {
	return util.RightEitherT[NegativeVerifierResult, R](r)
}
