//go:build gobra_full_backends || gobra_silicon_server

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/backend/ViperBackends.scala.
package backend

import (
	"sync"

	"gobra-direct/frontend"
	"gobra-direct/util"
	"gobra-direct/viper/server"
	vpr "gobra-direct/viper/silver"
)

// ViperServerBackend mirrors `abstract class ViperServerBackend(initialServer: Option[ViperCoreServer])`.
type ViperServerBackend struct {
	mu     sync.Mutex
	server server.ViperCoreServer
}

// NewViperServerBackend builds a server backend with an optional initial server.
func NewViperServerBackend(initialServer server.ViperCoreServer) *ViperServerBackend {
	return &ViperServerBackend{server: initialServer}
}

// ViperServerBackendVerifierConfig is the backend-specific configuration hook (getViperVerifierConfig).
type ViperServerBackendVerifierConfig func(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) ViperVerifierConfig

// Create returns a ViperServer instance backed by the (reused) ViperCoreServer. A fresh ViperServer is used per
// verification; the underlying core server is reused if one already exists.
func (s *ViperServerBackend) Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executionContext util.GobraExecutionContext, getViperVerifierConfig ViperServerBackendVerifierConfig) ViperVerifier {
	initializedServer := s.getOrCreateServer(cfg, executionContext)
	executor := initializedServer.Executor()
	// the executor used to verify is expected to correspond to the one used by the server:
	if executor != executionContext {
		panic("a different execution context is used than expected")
	}
	verifierConfig := getViperVerifierConfig(exePaths, cfg, pkgInfo)
	return NewViperServer(initializedServer, verifierConfig, cfg.AbortSignal, executor)
}

// getOrCreateServer returns the existing ViperCoreServer or creates one (Scala getOrCreateServer).
func (s *ViperServerBackend) getOrCreateServer(cfg frontend.Config, executionContext util.GobraExecutionContext) server.ViperCoreServer {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.server != nil {
		return s.server
	}
	serverConfig := []string{"--logLevel", cfg.LogLevel.Name()}
	if cfg.CacheFile != nil {
		serverConfig = append(serverConfig, "--cacheFile", *cfg.CacheFile)
	}

	// Scala: new ViperCoreServer(new ViperConfig(serverConfig))(executionContext) with DefaultVerificationServerStart
	created := newCoreServerWithDefaultStart(server.NewViperConfig(serverConfig), executionContext)
	// store server for next time:
	s.server = created
	return created
}

// ResetServer discards the core server so that a new one is created for the next verification.
func (s *ViperServerBackend) ResetServer() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.server = nil
}

// ViperServerWithSilicon mirrors `case class ViperServerWithSilicon(...) extends ViperServerBackend with SiliconBasedBackend`,
// value "VSWITHSILICON". Its options come from SiliconBasedBackend through super.
type ViperServerWithSilicon struct {
	*ViperServerBackend
}

func (ViperServerWithSilicon) Value() string { return "VSWITHSILICON" }

func (v ViperServerWithSilicon) buildOptions(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	return siliconBuildOptions(exePaths, cfg, pkgInfo)
}

// Create creates the server-backed verifier with a Silicon configuration.
func (v ViperServerWithSilicon) Create(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) ViperVerifier {
	return v.ViperServerBackend.Create(exePaths, cfg, pkgInfo, executor, func(exePaths []string, cfg frontend.Config, pkgInfo *frontend.PackageInfo) ViperVerifierConfig {
		options := v.buildOptions(exePaths, cfg, pkgInfo)
		return NewConfigWithSilicon(options)
	})
}

// coreServerWithDefaultStart is ViperCoreServer with DefaultVerificationServerStart.
type coreServerWithDefaultStart struct{ server.ViperCoreServerBase }

func newCoreServerWithDefaultStart(cfg *server.ViperConfig, executor server.VerificationExecutionContext) *coreServerWithDefaultStart {
	s := &coreServerWithDefaultStart{}
	s.InitSelf(s)
	s.InitViperCoreServer(cfg, executor)
	return s
}

func (*coreServerWithDefaultStart) Is_DefaultVerificationServerStart() {}

func (s *coreServerWithDefaultStart) Start(activeJobs int) server.UnitFuture {
	return server.DefaultVerificationServerStart_Start[*vpr.Program, vpr.Message](s, activeJobs)
}

var serverSiliconBackend = ViperServerWithSilicon{NewViperServerBackend(nil)}
