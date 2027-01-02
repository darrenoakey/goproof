// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silver SilFrontEndConfig.scala 0fc31d20 8caa794d,
// actual inherited source ScallopOption views on the same base owner.
// Return retained source pointers, not parsed native option values.
package silver

import "gobra-direct/viper/deps/scallop"

func(c *sourceSilFrontendConfig) ScopedSiliconSourceParseOnly()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.parseOnly==nil { return nil,false }
    return c.parseOnly,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceFile()(*scallop.SourceScallopOption[string],bool) {
    if !c.known() || c.projectName!="Silicon" || c.file==nil { return nil,false }
    return c.file,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceDependencies()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.dependencies==nil { return nil,false }
    return c.dependencies,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceNoTiming()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.noTiming==nil { return nil,false }
    return c.noTiming,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceSelect()(*scallop.SourceScallopOption[string],bool) {
    if !c.known() || c.projectName!="Silicon" || c.selectOption==nil { return nil,false }
    return c.selectOption,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceIgnoreFile()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.ignoreFile==nil { return nil,false }
    return c.ignoreFile,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceDisableCaching()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.disableCaching==nil { return nil,false }
    return c.disableCaching,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceEnableSmokeDetection()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.enableSmokeDetection==nil { return nil,false }
    return c.enableSmokeDetection,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceDisableDefaultPlugins()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.disableDefaultPlugins==nil { return nil,false }
    return c.disableDefaultPlugins,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourcePlugin()(*scallop.SourceScallopOption[string],bool) {
    if !c.known() || c.projectName!="Silicon" || c.plugin==nil { return nil,false }
    return c.plugin,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceDisableTerminationPlugin()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.disableTerminationPlugin==nil { return nil,false }
    return c.disableTerminationPlugin,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceDisableAdtPlugin()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.disableAdtPlugin==nil { return nil,false }
    return c.disableAdtPlugin,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceAssumeInjectivityOnInhale()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.assumeInjectivityOnInhale==nil { return nil,false }
    return c.assumeInjectivityOnInhale,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceRespectFunctionPrePermAmounts()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.respectFunctionPrePermAmounts==nil { return nil,false }
    return c.respectFunctionPrePermAmounts,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceSubmitForEvaluation()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.submitForEvaluation==nil { return nil,false }
    return c.submitForEvaluation,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceReportPartialResults()(*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.reportPartialResults==nil { return nil,false }
    return c.reportPartialResults,true
}
