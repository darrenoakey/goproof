// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// ten consecutive descriptor declarations after reportStateAfter.
// Original Silicon.name and Executor.scala ce86d778 pure name metadata,
// actual source module access required; no verification-rule invocation.
package silicon

import "gobra-direct/viper/deps/scallop"

type sourceDirectSiliconConfigReportingOptions struct {
    previous *sourceDirectSiliconConfigParallelOptions
    disableCatchingExceptions,enableBranchconditionReporting *scallop.SourceScallopOption[bool]
    setAxiomatizationFile,multisetAxiomatizationFile,sequenceAxiomatizationFile,mapAxiomatizationFile *scallop.SourceScallopOption[string]
    useOldAxiomatization,disableHavocHack407,conditionalizePermissions,alternativeFunctionVerificationOrder *scallop.SourceScallopOption[bool]
}

// Only the exact original metadata name interpolation for "R".
// Actual Executor module access is a required source dependency; no
// executor rule, resource state or operation is called here.
func sourceDirectSiliconHack407DescriptorName(module func()bool) (string,bool) {
    if module==nil || !module() { return "",false }
    return "___silicon_hack407_havoc_all_"+"R",true
}

func newSourceDirectSiliconConfigReportingOptions(previous *sourceDirectSiliconConfigParallelOptions,siliconModule *sourceDirectSiliconModuleWitness,executorModule func()bool) (*sourceDirectSiliconConfigReportingOptions,bool) {
    if previous==nil || previous.reportStateAfter==nil ||
        previous.previous==nil || previous.previous.previous==nil ||
        !siliconModule.known() || executorModule==nil { return nil,false }
    root:=previous.previous.previous.root()
    if root==nil || !root.Known() { return nil,false }
    v:=&sourceDirectSiliconConfigReportingOptions{previous:previous}
    m,known:=sourceDirectSiliconModuleAccess(siliconModule)
    if !known { return nil,false }
    v.disableCatchingExceptions,known=sourceDirectSiliconConfigFalseFlag(root,"disableCatchingExceptions",
        "Don't catch exceptions (can be useful for debugging problems with "+m.name+")")
    if !known { return nil,false }
    v.enableBranchconditionReporting,known=sourceDirectSiliconConfigFalseFlag(root,"enableBranchconditionReporting",
        "Report branch conditions (can be useful for assertions that fail on multiple branches)")
    if !known { return nil,false }
    v.setAxiomatizationFile,known=sourceDirectSiliconConfigStringOption(root,"setAxiomatizationFile",
        "Source file with set axiomatisation. If omitted, built-in one is used.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.multisetAxiomatizationFile,known=sourceDirectSiliconConfigStringOption(root,"multisetAxiomatizationFile",
        "Source file with multiset axiomatisation. If omitted, built-in one is used.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.sequenceAxiomatizationFile,known=sourceDirectSiliconConfigStringOption(root,"sequenceAxiomatizationFile",
        "Source file with sequence axiomatisation. If omitted, built-in one is used.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.mapAxiomatizationFile,known=sourceDirectSiliconConfigStringOption(root,"mapAxiomatizationFile",
        "Source file with map axiomatisation. If omitted, built-in one is used.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.useOldAxiomatization,known=sourceDirectSiliconConfigFalseFlag(root,"useOldAxiomatization",
        "Use Silicon's old axiomatization for sequences, sets, and multisets, "+
        "instead of the newer one shared with Carbon.")
    if !known { return nil,false }
    name,known:=sourceDirectSiliconHack407DescriptorName(executorModule)
    if !known { return nil,false }
    v.disableHavocHack407,known=sourceDirectSiliconConfigFalseFlag(root,"disableHavocHack407",
        "A Viper method call to "+name+
        ", where R is a field or predicate, results "+
        "in Silicon havocking all instances of R. See also Silicon issue #407.")
    if !known { return nil,false }
    v.conditionalizePermissions,known=sourceDirectSiliconConfigFalseFlag(root,"conditionalizePermissions",
        "Potentially reduces the number of symbolic execution paths, by conditionalising "+
        "permission expressions. E.g. rewrite \"b ==> acc(x.f, p)\" to \"acc(x.f, b ? p : none)\"."+
        "This is an experimental feature; report problems if you observe any.")
    if !known { return nil,false }
    v.alternativeFunctionVerificationOrder,known=sourceDirectSiliconConfigFalseFlag(root,"alternativeFunctionVerificationOrder",
        "Calculate the order in which functions are verified and function axioms become available in an "+
        "alternative way that takes dependencies between functions through predicate unfoldings into account. "+
        "This is more complete in some cases (see Silicon issue #355) but less complete in others (see test "+
        "all/issues/silicon/unofficial007).")
    if !known { return nil,false }
    // Next original prover descriptor requires the actual Z3ProverAPI
    // companion module, including its source typed static maps.
    return v,true
}
