// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/ViperBackendConfig.scala

package server

import (
	"fmt"

	"gobra-direct/viper/rt"
)

type ViperBackendConfig interface {
	Is_ViperBackendConfig()
	Backend_name() string
	PartialCommandLine() []string
	ToList() []string
}

func ViperBackendConfig_ToList(self ViperBackendConfig) []string {
	switch c := self.(type) {
	case *SiliconConfig:
		return rt.Prepend("silicon", self.PartialCommandLine())
	case *CarbonConfig:
		return rt.Prepend("carbon", self.PartialCommandLine())
	case *CustomConfig:
		return rt.Prepend("custom", rt.Prepend(c.Backend_name(), self.PartialCommandLine()))
	default:
		panic(rt.NewMatchError(self))
	}
}

type SiliconConfig struct {
	partialCommandLine []string
	backend_name string
}
func NewSiliconConfig(partialCommandLine []string) *SiliconConfig {
	return &SiliconConfig{partialCommandLine: partialCommandLine, backend_name: "silicon"}
}
func (*SiliconConfig) Is_ViperBackendConfig() {}
func (s *SiliconConfig) Backend_name() string { return s.backend_name }
func (s *SiliconConfig) PartialCommandLine() []string { return s.partialCommandLine }
func (s *SiliconConfig) ToList() []string { return ViperBackendConfig_ToList(s) }
func (*SiliconConfig) ProductPrefix() string { return "SiliconConfig" }
func (s *SiliconConfig) ProductElements() []any { return []any{s.partialCommandLine} }

type CarbonConfig struct {
	partialCommandLine []string
	backend_name string
}
func NewCarbonConfig(partialCommandLine []string) *CarbonConfig {
	return &CarbonConfig{partialCommandLine: partialCommandLine, backend_name: "carbon"}
}
func (*CarbonConfig) Is_ViperBackendConfig() {}
func (s *CarbonConfig) Backend_name() string { return s.backend_name }
func (s *CarbonConfig) PartialCommandLine() []string { return s.partialCommandLine }
func (s *CarbonConfig) ToList() []string { return ViperBackendConfig_ToList(s) }
func (*CarbonConfig) ProductPrefix() string { return "CarbonConfig" }
func (s *CarbonConfig) ProductElements() []any { return []any{s.partialCommandLine} }

type CustomConfig struct {
	partialCommandLine []string
	backend_name string
}
func NewCustomConfig(partialCommandLine []string, backend_name string) *CustomConfig {
	return &CustomConfig{partialCommandLine: partialCommandLine, backend_name: backend_name}
}
func (*CustomConfig) Is_ViperBackendConfig() {}
func (s *CustomConfig) Backend_name() string { return s.backend_name }
func (s *CustomConfig) PartialCommandLine() []string { return s.partialCommandLine }
func (s *CustomConfig) ToList() []string { return ViperBackendConfig_ToList(s) }
func (*CustomConfig) ProductPrefix() string { return "CustomConfig" }
func (s *CustomConfig) ProductElements() []any { return []any{s.partialCommandLine, s.backend_name} }

type ViperBackendConfigObjT struct{ _ byte }
var ViperBackendConfigObj = &ViperBackendConfigObjT{}
func (*ViperBackendConfigObjT) Apply(backendClassName string, args []string) ViperBackendConfig {
	switch backendClassName {
	case "silicon":
		return NewSiliconConfig(args)
	case "carbon":
		return NewCarbonConfig(args)
	default:
		return NewCustomConfig(args, backendClassName)
	}
}
func (c *ViperBackendConfigObjT) Apply2(backendClassName string, args string) ViperBackendConfig {
	return c.Apply(backendClassName, Helpers.GetArgListFromArgString(args))
}
func (c *ViperBackendConfigObjT) Apply3(args []string) ViperBackendConfig {
	if len(args) == 0 {
		panic(rt.NewIllegalArgumentException(fmt.Sprintf("cannot build ViperConfig from string `%s`", "List()")))
	}
	return c.Apply(args[0], args[1:])
}
