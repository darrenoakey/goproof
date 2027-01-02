//go:build !gobra_full_backends && !gobra_silicon_server

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/ViperBackends.scala.
package backend

import (
	"fmt"

	"gobra-direct/frontend"
)

// No optional verifier is constructed in the direct Silicon build.
func selectOptionalViperBackend(selected frontend.ViperBackend) (ViperBackend, error) {
	switch selected {
	case frontend.BackendCarbon, frontend.BackendViperServerSilicon, frontend.BackendViperServerCarbon:
		return nil, fmt.Errorf("backend %s is unavailable in this direct Silicon build; the full backend port is unfinished", selected)
	default:
		return nil, unknownViperBackend(selected)
	}
}
