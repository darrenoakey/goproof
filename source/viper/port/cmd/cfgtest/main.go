// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Command cfgtest prints the control flow graph of every method of a Viper program.
//
// Entry point: Silver src/main/scala/viper/silver/cfg/CfgTest.scala, object viper.silver.cfg.CfgTest

package main

import (
	"os"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

func main() {
	rt.Main(func() { silver.CfgTest.Main(os.Args[1:]) })
}
