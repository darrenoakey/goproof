//go:build gobra_silicon_server && !gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/http/ViperHttpServer.scala

package server

import "gobra-direct/viper/deps/akkahttp"

// The native Silicon-server profile does not expose the deferred Alloy generation route.
func (x *ViperHttpServer) optionalAlloyRoutes() []akkahttp.Route { return nil }
