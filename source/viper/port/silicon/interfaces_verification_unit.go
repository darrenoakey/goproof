// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/interfaces/VerificationUnit.scala

package silicon

import (
	"gobra-direct/viper/silver"
)

type VerificationUnit[U any] interface {
	silver.StatefulComponent
	Is_VerificationUnit()
	Units() []U
	Verify(s *State, unit U) []VerificationResult
}
