// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// final six eager option definitions before validation registration.
// Existing actual source provider companion owners supply their
// names; no option application, dependency analysis or solver call.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigFinalOptions struct {
    previous *sourceDirectSiliconConfigReportingOptions
    prover *scallop.SourceScallopOption[string]
    enableDebugging,enableUnsatCores *scallop.SourceScallopOption[bool]
    dependencyAnalysis *scallop.SourceScallopOption[string]
    enableDependencyAnalysisDebugging,disableInfeasiblePaths *scallop.SourceScallopOption[bool]
}

func(v *sourceDirectSiliconConfigFinalOptions) root() *scallop.SourceScallopRoot {
    if v==nil || v.previous==nil || v.previous.previous==nil ||
        v.previous.previous.previous==nil || v.previous.previous.previous.previous==nil {
        return nil
    }
    return v.previous.previous.previous.previous.root()
}

func sourceDirectConfigStdIOName(kind string,w *sourceStdIOProverModuleWitness) (string,bool) {
    m,known:=sourceStdIOProverModuleValue(kind,w)
    if !known || !sourceStdIOProverModuleKnown(m) { return "",false }
    return m.name,true
}
func sourceDirectConfigZ3APIName(w *sourceDirectZ3APIModuleWitness) (string,bool) {
    m,known:=sourceDirectZ3APIModuleAccess(w)
    if !known || !m.known() { return "",false }
    return m.name,true
}

func newSourceDirectSiliconConfigFinalOptions(previous *sourceDirectSiliconConfigReportingOptions,z3,cvc5 *sourceStdIOProverModuleWitness,api *sourceDirectZ3APIModuleWitness) (*sourceDirectSiliconConfigFinalOptions,bool) {
    if previous==nil || previous.alternativeFunctionVerificationOrder==nil ||
        !z3.known() || !cvc5.known() || !api.known() { return nil,false }
    v:=&sourceDirectSiliconConfigFinalOptions{previous:previous}
    root:=v.root()
    if root==nil || !root.Known() { return nil,false }

    // Original eager descriptor String interpolation: independent
    // Z3, Cvc5, Z3-API, then repeated default Z3 module demands.
    z3Name,known:=sourceDirectConfigStdIOName("Z3",z3)
    if !known { return nil,false }
    cvc5Name,known:=sourceDirectConfigStdIOName("cvc5",cvc5)
    if !known { return nil,false }
    apiName,known:=sourceDirectConfigZ3APIName(api)
    if !known { return nil,false }
    descriptionDefault,known:=sourceDirectConfigStdIOName("Z3",z3)
    if !known { return nil,false }
    v.prover,known=sourceDirectSiliconConfigStringOption(root,"prover",
        "One of the provers "+z3Name+", "+cvc5Name+", "+apiName+". "+
        "(default: "+descriptionDefault+").",
        func()(sourceoption.Option[string],bool){
            // Original Some(Z3ProverStdIO.name) by-name default.
            name,known:=sourceDirectConfigStdIOName("Z3",z3)
            if !known { return sourceoption.Option[string]{},false }
            return sourceoption.Some(name),true
        })
    if !known { return nil,false }
    v.enableDebugging,known=sourceDirectSiliconConfigFalseFlag(root,"enableDebugging",
        "Enable debugging mode")
    if !known { return nil,false }
    v.enableUnsatCores,known=sourceDirectSiliconConfigFalseFlag(root,"enableUnsatCores",
        "Name all assertions sent to the prover and retrieve (but discard) the UNSAT core after each successful "+
        "proof. The cores are not reported. Useful for evaluating the overhead of this feature in an isolated manner. "+
        "Requires the prover argument unsat-core=true.")
    if !known { return nil,false }
    v.dependencyAnalysis,known=sourceDirectSiliconConfigStringOption(root,"dependencyAnalysis",
        "Enable dependency analysis and set the commands (separated by ;) to be executed after verification. "+
        "The available commands are `interactive` and all commands supported by the interactive CLI tool",
        sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.enableDependencyAnalysisDebugging,known=sourceDirectSiliconConfigFalseFlag(root,"enableDependencyAnalysisDebugging",
        "Enable debugging for the verification dependency analysis")
    if !known { return nil,false }
    v.disableInfeasiblePaths,known=sourceDirectSiliconConfigFalseFlag(root,"disableInfeasiblePaths",
        "This flag makes the dependency analysis faster by skipping the analysis of infeasible paths, but it may produce unsound results "+
        "where the dependencies of a proof obligation in an infeasible branch are not completely listed")
    if !known { return nil,false }
    // Original dependencyAnalysisEnabled/Options/analyzeInfeasiblePaths
    // lazy values are not demanded by this eager option prefix.
    // Validation registration and final verify() remain separate.
    return v,true
}
