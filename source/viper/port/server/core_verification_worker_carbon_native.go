//go:build gobra_silicon_server && !gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/VerificationWorker.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// The native Silicon-server profile does not provide the deferred built-in Carbon class.
func registerCarbonBackendClass(_ *rt.SyncMap[string, BackendConstructor]) {}

// A Carbon command in this profile fails explicitly; it never runs Silicon or a custom class instead.
func newCarbonBackendFrontend(_ silver.Reporter, _ *logging.Logger) silver.SilFrontend {
	panic(NewViperServerBackendNotFoundException("carbon (unavailable in native Silicon-server profile)"))
}
