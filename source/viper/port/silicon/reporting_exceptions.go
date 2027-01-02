// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/Exceptions.scala

package silicon

import (
	"fmt"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// SiliconException is the common super-trait of Silicon's exceptions.
type SiliconException interface {
	error
	Is_SiliconException()
	AsViperError() silver.AbstractError
}

// ExternalToolError is raised when an external tool fails.
type ExternalToolError struct {
	*rt.RuntimeException
	tool         string
	message      string
	asViperError silver.AbstractError
}

// NewExternalToolError constructs an ExternalToolError and its anonymous AbstractError.
func NewExternalToolError(tool string, message string) *ExternalToolError {
	x := &ExternalToolError{RuntimeException: &rt.RuntimeException{Throwable: rt.NewThrowable("viper.silicon.reporting.ExternalToolError", message)}, tool: tool, message: message}
	v := &reportingExternalToolViperError{tool: tool, message: message}
	v.InitAbstractErrorBase(v)
	x.asViperError = v
	return x
}

func (*ExternalToolError) Is_SiliconException()                 {}
func (x *ExternalToolError) Tool() string                       { return x.tool }
func (x *ExternalToolError) Message() string                    { return x.message }
func (x *ExternalToolError) AsViperError() silver.AbstractError { return x.asViperError }
func (*ExternalToolError) ProductPrefix() string                { return "ExternalToolError" }
func (x *ExternalToolError) ProductElements() []any             { return []any{x.tool, x.message} }

// reportingExternalToolViperError is the anonymous AbstractError of ExternalToolError.
type reportingExternalToolViperError struct {
	silver.AbstractErrorBase
	tool    string
	message string
}

func (*reportingExternalToolViperError) Pos() silver.Position { return silver.NoPosition }
func (*reportingExternalToolViperError) FullId() string       { return "external.tool.error" }
func (e *reportingExternalToolViperError) ReadableMessage() string {
	return fmt.Sprintf("Problem with external tool %s: %s", e.tool, e.message)
}

// ProverInteractionFailed is raised when the interaction with a prover fails.
type ProverInteractionFailed struct {
	*rt.RuntimeException
    sourceSelf *ProverInteractionFailed
    sourceRuntime *rt.RuntimeException
	proverId     string
	message      string
	asViperError silver.AbstractError
}

// NewProverInteractionFailed constructs a ProverInteractionFailed and its anonymous AbstractError.
func NewProverInteractionFailed(proverId string, message string) *ProverInteractionFailed {
	x := &ProverInteractionFailed{RuntimeException: &rt.RuntimeException{Throwable: rt.NewThrowable("viper.silicon.reporting.ProverInteractionFailed", message)}, proverId: proverId, message: message}
	v := &reportingProverInteractionFailedViperError{proverId: proverId, message: message}
	v.InitAbstractErrorBase(v)
	x.asViperError = v
    x.sourceSelf=x
    x.sourceRuntime=x.RuntimeException
	return x
}

// Actual constructor-owned reporting exception, not an external or
// copied native struct containing an exported RuntimeException.
func (x *ProverInteractionFailed) ScopedSourceReportingExceptionBound()bool{
    return x!=nil&&x.sourceSelf==x&&x.sourceRuntime!=nil&&x.RuntimeException==x.sourceRuntime
}

func (*ProverInteractionFailed) Is_SiliconException()                 {}
func (x *ProverInteractionFailed) ProverId() string                   { return x.proverId }
func (x *ProverInteractionFailed) Message() string                    { return x.message }
func (x *ProverInteractionFailed) AsViperError() silver.AbstractError { return x.asViperError }
func (*ProverInteractionFailed) ProductPrefix() string                { return "ProverInteractionFailed" }
func (x *ProverInteractionFailed) ProductElements() []any             { return []any{x.proverId, x.message} }

// reportingProverInteractionFailedViperError is the anonymous AbstractError of ProverInteractionFailed.
type reportingProverInteractionFailedViperError struct {
	silver.AbstractErrorBase
	proverId string
	message  string
}

func (*reportingProverInteractionFailedViperError) Pos() silver.Position { return silver.NoPosition }
func (*reportingProverInteractionFailedViperError) FullId() string {
	return "prover.interaction.failed"
}
func (e *reportingProverInteractionFailedViperError) ReadableMessage() string {
	return fmt.Sprintf("Interaction with prover (instance %s) failed: %s", e.proverId, e.message)
}
