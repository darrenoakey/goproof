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
	"os"
	"path/filepath"
	"strconv"

	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/resources"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	vpr "gobra-direct/viper/silver"
)

// ViperBackend mirrors `trait ViperBackend extends CliEnumConverter.EnumCase`.
type ViperBackend interface {
	// Value is the CLI selector value (EnumCase.value).
	Value() string
	// Create constructs the verifier for this backend.
	Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) ViperVerifier
	// buildOptions is the protected Scala method, which each backend specialises.
	buildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string
}

// baseBuildOptions mirrors ViperBackend.buildOptions (the trait's concrete body).
func baseBuildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	var options []string

	options = append(options, exePaths...)
	if cfg.AssumeInjectivityOnInhale {
		options = append(options, "--assumeInjectivityOnInhale")
	}
	if cfg.HyperMode {
		options = append(options, "--plugin", "viper.silver.plugin.sif.SIFPlugin")
		// since Gobra adds gotos to handle return statements, which might jump out of a loop, we cannot use the default
		// encoding of gotos in the SIFExtendedTransformer:
		vpr.ConfigObj.SetEnableGotoLowEventEncoding(true)
		vpr.ConfigObj.SetEnableExperimentalFeatures(cfg.EnableExperimentalHyperFeatures)
		// Report the transformed program when the SIF plugin invokes the callback.
		vpr.ConfigObj.SetTransformedProgramCallback(rt.Some(func(encoded *vpr.Program) {
			cfg.Reporter.Report(reporting.NewSIFEncodedViperMessage(cfg.TaskName, packageSourceNames(cfg, pkgInfo), func() *vpr.Program { return encoded }))
		}))
	}

	return options
}

// siliconBuildOptions mirrors SiliconBasedBackend.buildOptions.
func siliconBuildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	options := baseBuildOptions(exePaths, cfg, pkgInfo)
	options = append(options, "--logLevel", "ERROR")
	options = append(options, "--disableCatchingExceptions")
	if cfg.ConditionalizePermissions {
		options = append(options, "--conditionalizePermissions")
	}
	if cfg.Z3APIMode {
		options = append(options, "--prover="+silicon.Z3ProverAPIObj.Name())
	}
	if cfg.DisableNL {
		options = append(options, "--disableNL")
	}
	if cfg.UnsafeWildcardOptimization {
		options = append(options, "--unsafeWildcardOptimization")
	}
	options = append(options, "--moreJoins="+strconv.Itoa(cfg.MoreJoins.ViperValue()))
	var mceSiliconOpt string
	switch cfg.MceMode {
	case frontend.MCEDisabled:
		mceSiliconOpt = "0"
	case frontend.MCEEnabled:
		mceSiliconOpt = "1"
	case frontend.MCEOnDemand:
		mceSiliconOpt = "2"
	default:
		panic(fmt.Sprintf("unknown MCE mode %q", cfg.MceMode))
	}
	options = append(options, "--exhaleMode="+mceSiliconOpt)
	// Gobra seems to be much slower with the new silicon axiomatization of collections.
	// For now, we stick to the old one.
	options = append(options, "--useOldAxiomatization")
	if cfg.ParallelizeBranches {
		options = append(options, "--parallelizeBranches")
	}
	if cfg.DisableSetAxiomatization {
		// Since resources are stored within the .jar archive, we cannot directly pass the axiom file to Silicon.
		tmpPath := "gobra_tmp"
		axiomTmpPath := filepath.Join(tmpPath, "noaxioms_sets.vpr")
		axiom, err := resources.FS.ReadFile("noaxioms/sets.vpr")
		if err != nil {
			panic(err)
		}

		if err := os.MkdirAll(tmpPath, 0o777); err != nil {
			panic(err)
		}
		// Scala discards the Try returned by Using around the write.
		_ = os.WriteFile(axiomTmpPath, axiom, 0o666)

		options = append(options, "--setAxiomatizationFile", axiomTmpPath)
	}
	if cfg.AssertTimeout != nil {
		options = append(options, fmt.Sprintf("--assertTimeout=%d", *cfg.AssertTimeout))
	}

	return options
}

// SiliconBackend mirrors `object SiliconBackend extends SiliconBasedBackend` with value "SILICON".
type SiliconBackend struct{}

func (SiliconBackend) Value() string { return "SILICON" }

func (SiliconBackend) buildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	return siliconBuildOptions(exePaths, cfg, pkgInfo)
}

// Create builds a direct Silicon verifier over the Silicon options.
func (b SiliconBackend) Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) ViperVerifier {
	options := b.buildOptions(exePaths, cfg, pkgInfo)
	return NewSilicon(options)
}

// packageSourceNames mirrors config.packageInfoInputMap(pkgInfo).map(_.name) (ViperBackends.scala:42).
func packageSourceNames(cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
    // ViperBackends.scala42: actual selected source Config Map.apply
    // at the existing delayed SIF callback, not before encoding.
    if cfg.ScopedStatsTaskLifetime()!=nil{
        sources:=cfg.RequireScopedSourcePackageInputs(pkgInfo)
        names:=make([]string,len(sources))
        for i,source:=range sources{names[i]=source.Name()}
        return names
    }
	sources, found := cfg.PackageInfoInputMap[pkgInfo]
	if !found {
		for key, input := range cfg.PackageInfoInputMap {
			if key.Equals(pkgInfo) {
				sources, found = input, true
				break
			}
		}
	}
	if !found {
		// Map.apply fails with the key's Object.toString.
		panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: viper.gobra.frontend.PackageInfo@%x", uint32(pkgInfo.HashCode()))))
	}
	names := make([]string, len(sources))
	for i, source := range sources {
		names[i] = source.Name()
	}
	return names
}

// CheckViperBackend checks availability in this build without starting a verifier.
func CheckViperBackend(selected frontend.ViperBackend) error {
	_, err := selectViperBackend(selected)
	return err
}

func selectViperBackend(selected frontend.ViperBackend) (ViperBackend, error) {
	if selected == frontend.BackendSilicon {
		return SiliconBackend{}, nil
	}
	return selectOptionalViperBackend(selected)
}

func unknownViperBackend(selected frontend.ViperBackend) error {
	return fmt.Errorf("unknown backend %q", selected)
}
