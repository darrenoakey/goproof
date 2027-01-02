// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Command silicon starts the Viper verifier Silicon without a JVM.
//
// Entry point: Silicon src/main/scala/Silicon.scala, object viper.silicon.SiliconRunner (assembly mainClass)

package main

import (
	"os"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
)

func main() {
	rt.Main(func() { silicon.SiliconRunner.Main(os.Args[1:]) })
}
