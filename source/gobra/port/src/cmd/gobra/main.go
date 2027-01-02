// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/Gobra.scala, object GobraRunner.main
// (Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 63fb99e2aede37ab823918590ec893f10a00b9da), line 414.
//
// Status: whole-source-uncompiled. Source-only entry point; not built, tested or formatted.
//
// All of main's argument parsing (ScallopGobraConfig), copyright/version and
// printConfig handling, backend result mapping, exception reporting,
// executor.terminate() and sys.exit(exitCode) are already implemented in
// gobra.(*GobraRunner).Main (port/src/gobra.go). This command supplies the two
// running-program dependencies that Main takes as parameters in Go:
//   - frontend.LoadPackageResolverBuiltinResources(frontend.PackageResolver{}),
//     the builtin/stub resources Scala holds in the PackageResolver singleton;
//   - a DefaultGobraExecutionContext built from the real Viper port
//     core.NewDefaultVerificationExecutionContext with the Scala defaults
//     "Actor_System", "thread" and None (Go has no default arguments).
//
// rt.Main reproduces the JVM launcher around a static main method: an
// exception escaping before Gobra's own try/finally is printed to stderr and
// exits 1, all as for the Scala launcher. gobra.Main's own deferred handler
// handles the rest, terminates the executor and calls gobra.Exit(exitCode),
// which runs shutdown hooks and ends the process, as sys.exit does.
package main

import (
	"os"

	gobra "gobra-direct"
	"gobra-direct/frontend"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

func main() {
	rt.Main(func() {
		resolver := frontend.LoadPackageResolverBuiltinResources(frontend.PackageResolver{})
		runner := gobra.NewGobraRunner(resolver, func() util.GobraExecutionContext {
			return &util.DefaultGobraExecutionContext{
				DefaultVerificationExecutionContext: core.NewDefaultVerificationExecutionContext("Actor_System", "thread", rt.None[int]()),
			}
		})
		runner.Main(os.Args[1:])
	})
}
