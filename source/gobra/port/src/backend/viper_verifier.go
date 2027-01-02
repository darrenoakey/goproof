// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/backend/ViperVerifier.scala
package backend

import (
	"gobra-direct/reporting"
	"gobra-direct/util"
	vpr "gobra-direct/viper/silver"
)

// ViperVerifier specializes Backend for Silver programs. The explicit Verify
// signature names the Gobra pipeline's result alias for the specialized type.
type ViperVerifier interface {
	Backend[string, vpr.Reporter, *vpr.Program, reporting.NegativeVerifierResult, vpr.VerificationResult]
	Verify(programID string, reporter vpr.Reporter, program *vpr.Program, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[vpr.VerificationResult]
}
