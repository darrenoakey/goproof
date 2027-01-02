// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected actual Config identity/ordinary ABI separation. Source option
// identity is not projected into unrelated native ScallopOption/rt.Option.
// Unqualified ordinary routes fail before any native parser or value read.
package silicon

import (
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

func(c *Config) requireOrdinaryConfigProjection() {
    if c!=nil && c.sourceDirect!=nil {
        panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config ordinary ABI projection held"})
    }
}

// Only the reciprocal actual source constructor and all existing retained
// lazy-field witnesses qualify this native identity. No ordinary fields.
func(c *Config) sourceDirectBoundOwner()*sourceDirectSiliconConfigOwner {
    if c!=nil {
        owner:=c.sourceDirect
        if owner!=nil && owner.native==c && owner.sourceComplete() && owner.nativeBinding!=nil &&
            c.sourceFlyweight.known(c) && c.sourceSaturation.known(c) && c.sourceDependency.known(c) {
            return owner
        }
    }
    panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config native owner unavailable"})
}

// The inherited ordinary ABI is likewise not a source option view.
// These explicit forwards preserve the existing native superclass
// behavior only on the ordinary path; the actual source base getters
// are separate and retain source Option identity.
func(c *Config) ProjectName() string {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        name,known:=owner.base.ScopedSiliconSourceProjectName()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.projectName unavailable"}) }
        return name
    }
    return c.SilFrontendConfigBase.ProjectName()
}
func(c *Config) SetProjectName(value string) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.SetProjectName(value) }
func(c *Config) Error() rt.Option[string] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Error() }
func(c *Config) SetError(value rt.Option[string]) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.SetError(value) }
func(c *Config) ParseOnly() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ParseOnly() }
func(c *Config) File() silver.ScallopOption[string] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.File() }
func(c *Config) Dependencies() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Dependencies() }
func(c *Config) NoTiming() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.NoTiming() }
func(c *Config) Select() silver.ScallopOption[string] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Select() }
func(c *Config) IgnoreFile() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.IgnoreFile() }
func(c *Config) DisableCaching() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.DisableCaching() }
func(c *Config) IdeModeAdvanced() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.IdeModeAdvanced() }
func(c *Config) EnableSmokeDetection() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.EnableSmokeDetection() }
func(c *Config) DisableDefaultPlugins() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.DisableDefaultPlugins() }
func(c *Config) Plugin() silver.ScallopOption[string] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Plugin() }
func(c *Config) Counterexample() silver.ScallopOption[silver.CounterexampleModel] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Counterexample() }
func(c *Config) DisableTerminationPlugin() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.DisableTerminationPlugin() }
func(c *Config) DisableAdtPlugin() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.DisableAdtPlugin() }
func(c *Config) AssumeInjectivityOnInhale() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.AssumeInjectivityOnInhale() }
func(c *Config) RespectFunctionPrePermAmounts() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.RespectFunctionPrePermAmounts() }
func(c *Config) SubmitForEvaluation() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.SubmitForEvaluation() }
func(c *Config) ReportPartialResults() silver.ScallopOption[bool] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ReportPartialResults() }
func(c *Config) ValidateFileOpt(name,path string) rt.Either[string,struct{}] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ValidateFileOpt(name,path) }
func(c *Config) ValidateFileOpt2(option silver.ScallopOption[string]) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.ValidateFileOpt2(option) }
func(c *Config) ValidateOptFileIgnoreFile() rt.Either[string,struct{}] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ValidateOptFileIgnoreFile() }
func(c *Config) Banner() string { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Banner() }
func(c *Config) FailOptions(e error) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.FailOptions(e) }
func(c *Config) Verify() { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.Verify() }
