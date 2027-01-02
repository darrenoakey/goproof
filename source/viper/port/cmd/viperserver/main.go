// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Command viperserver starts ViperServer without a JVM.
//
// Entry point: ViperServer src/main/scala/viper/server/ViperServerRunner.scala, object viper.server.ViperServerRunner (assembly mainClass)

package main

import (
	"os"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/server"
)

func main() {
	rt.Main(func() { server.ViperServerRunner.Main(os.Args[1:]) })
}
