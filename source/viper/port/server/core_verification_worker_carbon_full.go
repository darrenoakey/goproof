//go:build !gobra_silicon_server || gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/VerificationWorker.scala

package server

import (
	"gobra-direct/viper/carbon"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

func registerCarbonBackendClass(m *rt.SyncMap[string, BackendConstructor]) {
	m.Put("viper.carbon.CarbonFrontend", func(reporter silver.Reporter, logger *logging.Logger) any {
		return carbon.NewCarbonFrontend(reporter, logger)
	})
}

// The built-in Carbon command retains its own constructor, independent of custom registrations.
func newCarbonBackendFrontend(reporter silver.Reporter, logger *logging.Logger) silver.SilFrontend {
	return carbon.NewCarbonFrontend(reporter, logger)
}
