//go:build gobra_silicon_server && !gobra_full_backends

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

// The Silicon-server profile requires the matching native ViperServer profile.
// Carbon remains explicitly unavailable; no alternative verifier is selected.
func selectOptionalViperBackend(selected frontend.ViperBackend) (ViperBackend, error) {
	switch selected {
	case frontend.BackendViperServerSilicon:
		return serverSiliconBackend, nil
	case frontend.BackendCarbon, frontend.BackendViperServerCarbon:
		return nil, fmt.Errorf("backend %s is unavailable in this Silicon server build; the Carbon backend port is unfinished", selected)
	default:
		return nil, unknownViperBackend(selected)
	}
}
