// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/reporting/BackTranslator.scala,
// blob 7b4d3f32fe4c940f4e5360ae1ae9fff8e1f2134b.
//
// Integration contract: backend.BackendSuccess and backend.BackendFailure implement
// BackendVerifierResult, and backend.BackendResult includes it. Package backend imports
// reporting, so its result types cannot be named here.
package reporting

import (
	"gobra-direct/util/scalasilver"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// ErrorBackTranslator translates Silver errors and reasons to Gobra ones. The two
// Scala overloads of translate have separate names, since Go has no overloading.
type ErrorBackTranslator interface {
	TranslateError(err silver.VerificationError) VerificationError
	TranslateReason(reason silver.ErrorReason) VerificationErrorReason
}

// BackTrackInfo holds the transformers collected by the encoding, in source order.
type BackTrackInfo struct {
	ErrorT  []ErrorTransformer
	ReasonT []ReasonTransformer
}

// ErrorTransformer is a Scala PartialFunction: the second result is false where
// the function is undefined.
type ErrorTransformer = func(silver.VerificationError) (VerificationError, bool)

// ReasonTransformer is the partial function for reasons, see ErrorTransformer.
type ReasonTransformer = func(silver.ErrorReason) (VerificationErrorReason, bool)

// BackendVerifierResult is the view of the sealed trait BackendVerifier.Result that
// BackTranslate matches on. Success returns failed == false; Failure(errors,
// backtrack) returns its two fields and failed == true.
type BackendVerifierResult interface {
	BackTranslationFailure() (errors []silver.VerificationError, backtrack BackTrackInfo, failed bool)
}

// BackTranslate translates a backend result to a Gobra result. The second argument
// is the frontend.Config, which is unused in Scala too; it has type any because
// package frontend imports reporting. As in Scala, a failure without errors
// violates the requirement of VerifierResult.Failure and panics.
func BackTranslate(result BackendVerifierResult, _ any) VerifierResult {
	errors, backtrack, failed := result.BackTranslationFailure()
	if !failed {
		return Success
	}
	errorTranslator := NewDefaultErrorBackTranslator(backtrack)
	translated := make([]VerifierError, 0, len(errors))
	for _, err := range errors {
		translated = append(translated, errorTranslator.TranslateError(err))
	}
	return NewFailure(translated)
}

// CausedBy is the extension method RichErrorMessage.causedBy. Node equality ignores
// positions, hence they are compared separately.
func CausedBy(err silver.ErrorMessage, node interface {
	silver.Node
	silver.Positioned
}) bool {
	offendingNode := err.OffendingNode()
	return rt.Equal(node, offendingNode) && rt.Equal(node.Pos(), offendingNode.Pos())
}

// ScopedSourceCausedByUnavailable is technical evidence: an unadmitted
// node or position law is not a false PartialFunction guard or a Gobra
// semantic diagnostic.
type ScopedSourceCausedByUnavailable struct{Stage string}
func (e *ScopedSourceCausedByUnavailable) Error()string{
    return "scoped source CausedBy equality unavailable: "+e.Stage
}

// BackTranslator.scala38: evaluate node == error.offendingNode first,
// and only on true evaluate node.pos == error.offendingNode.pos,
// including the second offendingNode read at the source demand.
func ScopedSourceCausedBy(err silver.ErrorMessage,node interface{silver.Node;silver.Positioned})bool{
    same,known:=scalasilver.SourceCauseNodeEqual(node,err.OffendingNode())
    if !known{panic(&ScopedSourceCausedByUnavailable{Stage:"node"})}
    if !same{return false}
    same,known=scalasilver.SourceCausePositionEqual(node.Pos(),err.OffendingNode().Pos())
    if !known{panic(&ScopedSourceCausedByUnavailable{Stage:"position"})}
    return same
}
