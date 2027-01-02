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
func sourceDirectNativeConfigOwner(c *Config)(*sourceDirectSiliconConfigOwner,bool) {
    if c!=nil {
        owner:=c.sourceDirect
        if owner!=nil && owner.native==c && owner.sourceComplete() && owner.nativeBinding!=nil &&
            c.sourceFlyweight.known(c) && c.sourceSaturation.known(c) && c.sourceDependency.known(c) {
            return owner,true
        }
    }
    return nil,false
}
func(c *Config) sourceDirectBoundOwner()*sourceDirectSiliconConfigOwner {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if known { return owner }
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
func(c *Config) ParseOnly() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceParseOnly()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.parseOnly unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.ParseOnly()
}
func(c *Config) File() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceFile()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.file unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.File()
}
func(c *Config) Dependencies() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceDependencies()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.dependencies unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.Dependencies()
}
func(c *Config) NoTiming() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceNoTiming()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.noTiming unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.NoTiming()
}
func(c *Config) Select() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceSelect()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.selectOption unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.Select()
}
func(c *Config) IgnoreFile() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceIgnoreFile()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.ignoreFile unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.IgnoreFile()
}
func(c *Config) DisableCaching() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceDisableCaching()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.disableCaching unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.DisableCaching()
}
func(c *Config) IdeModeAdvanced() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceIdeModeAdvanced()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.ideModeAdvanced unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.IdeModeAdvanced()
}
func(c *Config) EnableSmokeDetection() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceEnableSmokeDetection()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.enableSmokeDetection unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.EnableSmokeDetection()
}
func(c *Config) DisableDefaultPlugins() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceDisableDefaultPlugins()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.disableDefaultPlugins unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.DisableDefaultPlugins()
}
func(c *Config) Plugin() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourcePlugin()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.plugin unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.Plugin()
}
func(c *Config) Counterexample() silver.ScallopOption[silver.CounterexampleModel] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceCounterexample()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.counterexample unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.Counterexample()
}
func(c *Config) DisableTerminationPlugin() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceDisableTerminationPlugin()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.disableTerminationPlugin unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.DisableTerminationPlugin()
}
func(c *Config) DisableAdtPlugin() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceDisableAdtPlugin()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.disableAdtPlugin unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.DisableAdtPlugin()
}
func(c *Config) AssumeInjectivityOnInhale() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceAssumeInjectivityOnInhale()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.assumeInjectivityOnInhale unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.AssumeInjectivityOnInhale()
}
func(c *Config) RespectFunctionPrePermAmounts() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceRespectFunctionPrePermAmounts()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.respectFunctionPrePermAmounts unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.RespectFunctionPrePermAmounts()
}
func(c *Config) SubmitForEvaluation() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceSubmitForEvaluation()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.submitForEvaluation unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.SubmitForEvaluation()
}
func(c *Config) ReportPartialResults() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().base.ScopedSiliconSourceReportPartialResults()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.reportPartialResults unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.SilFrontendConfigBase.ReportPartialResults()
}
func(c *Config) ValidateFileOpt(name,path string) rt.Either[string,struct{}] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ValidateFileOpt(name,path) }
func(c *Config) ValidateFileOpt2(option silver.ScallopOption[string]) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.ValidateFileOpt2(option) }
func(c *Config) ValidateOptFileIgnoreFile() rt.Either[string,struct{}] { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.ValidateOptFileIgnoreFile() }
func(c *Config) Banner() string { c.requireOrdinaryConfigProjection(); return c.SilFrontendConfigBase.Banner() }
func(c *Config) FailOptions(e error) { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.FailOptions(e) }
func(c *Config) Verify() { c.requireOrdinaryConfigProjection(); c.SilFrontendConfigBase.Verify() }
