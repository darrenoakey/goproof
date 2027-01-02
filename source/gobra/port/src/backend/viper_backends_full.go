//go:build gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/ViperBackends.scala.
package backend

import (
	"gobra-direct/frontend"
	"gobra-direct/util"
)

// carbonBuildOptions mirrors CarbonBasedBackend.buildOptions, which adds nothing to the base options.
func carbonBuildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	return baseBuildOptions(exePaths, cfg, pkgInfo)
}

// CarbonBackend mirrors `object CarbonBackend extends CarbonBasedBackend` with value "CARBON".
type CarbonBackend struct{}

func (CarbonBackend) Value() string { return "CARBON" }

func (CarbonBackend) buildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	return carbonBuildOptions(exePaths, cfg, pkgInfo)
}

// Create builds a direct Carbon verifier. The adapter requires Viper Carbon.
func (b CarbonBackend) Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) ViperVerifier {
	options := b.buildOptions(exePaths, cfg, pkgInfo)
	return NewCarbon(options)
}

// ViperServerWithCarbon mirrors `case class ViperServerWithCarbon(...) extends ViperServerBackend with CarbonBasedBackend`,
// value "VSWITHCARBON". Its options are the base options only.
type ViperServerWithCarbon struct {
	*ViperServerBackend
}

func (ViperServerWithCarbon) Value() string { return "VSWITHCARBON" }

func (v ViperServerWithCarbon) buildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	return carbonBuildOptions(exePaths, cfg, pkgInfo)
}

// Create creates the server-backed verifier with a Carbon configuration.
func (v ViperServerWithCarbon) Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) ViperVerifier {
	return v.ViperServerBackend.Create(exePaths, cfg, pkgInfo, executor, func(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) ViperVerifierConfig {
		options := v.buildOptions(exePaths, cfg, pkgInfo)
		return NewConfigWithCarbon(options)
	})
}

var serverCarbonBackend = ViperServerWithCarbon{NewViperServerBackend(nil)}

func selectOptionalViperBackend(selected frontend.ViperBackend) (ViperBackend, error) {
	switch selected {
	case frontend.BackendCarbon:
		return CarbonBackend{}, nil
	case frontend.BackendViperServerSilicon:
		return serverSiliconBackend, nil
	case frontend.BackendViperServerCarbon:
		return serverCarbonBackend, nil
	default:
		return nil, unknownViperBackend(selected)
	}
}
