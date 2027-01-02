//go:build gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/Carbon.scala.
//
// The Go package gobra-direct/viper/carbon does not exist yet, so this file stays
// behind its build tag. It targets Carbon directly; no substitute is used.
package backend

import (
	"time"

	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/carbon"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// Carbon mirrors class Carbon(commandLineArguments: Seq[String]) extends ViperVerifier.
type Carbon struct {
	commandLineArguments []string
}

var _ ViperVerifier = (*Carbon)(nil)

// NewCarbon constructs a Carbon verifier over the Carbon command-line arguments.
func NewCarbon(commandLineArguments []string) *Carbon {
	return &Carbon{commandLineArguments: append([]string(nil), commandLineArguments...)}
}

// Verify runs Carbon asynchronously and reports the overall outcome (Carbon.scala:24-44).
func (s *Carbon) Verify(_ string, rep vpr.Reporter, program *vpr.Program, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[vpr.VerificationResult] {
	return verificationFutureWithProducerJoin(executor,scopedDirectBackendProducerJoin(rep),func() backendEither {
		carbonApi := carbon.NewCarbonFrontendAPI(rep)

		startTime := time.Now().UnixMilli()
		carbonApi.Initialize(s.commandLineArguments)
		result := carbonApi.Verify(program)
		carbonApi.Stop()

		switch f := result.(type) {
		case *vpr.SuccessT:
			rep.Report(vpr.NewOverallSuccessMessage(carbonApi.Verifier().Name(), time.Now().UnixMilli()-startTime))
		case *vpr.Failure:
			rep.Report(vpr.NewOverallFailureMessage(carbonApi.Verifier().Name(), time.Now().UnixMilli()-startTime, f))
		default:
			panic(rt.NewMatchError(result))
		}

		return backendEither{Right: result}
	})
}
