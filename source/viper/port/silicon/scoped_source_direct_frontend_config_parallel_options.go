// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// next seven consecutive option declarations through reportStateAfter.
// Actual Runtime.getRuntime source owner and separate processor-count
// demands, no physical parallel execution or configuration access.
package silicon

import (
    "strconv"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigParallelOptions struct {
    previous *sourceDirectSiliconConfigEnumOptions
    numberOfParallelVerifiers *scallop.SourceScallopOption[int32]
    parallelizeBranches,generateBlockMessages,printTranslatedProgram,printMethodCFGs *scallop.SourceScallopOption[bool]
    logConfig *scallop.SourceScallopOption[string]
    reportStateAfter *scallop.SourceScallopOption[int32]
}

func newSourceDirectSiliconConfigParallelOptions(previous *sourceDirectSiliconConfigEnumOptions,w *sourceDirectConfigRuntimeWitness) (*sourceDirectSiliconConfigParallelOptions,bool) {
    if previous==nil || previous.stateConsolidationMode==nil ||
        previous.previous==nil || !w.known() { return nil,false }
    root:=previous.previous.root()
    if root==nil || !root.Known() { return nil,false }
    v:=&sourceDirectSiliconConfigParallelOptions{previous:previous}

    // Original eager String interpolation demand before opt; the
    // original by-name default queries Runtime independently later.
    processors,known:=sourceDirectConfigProcessorCount(w)
    if !known { return nil,false }
    description:="Number of verifiers (and therefore also prover instances) run in parallel for method verification."+
        "A value of 1 leads to sequential method verification. "+
        "Functions and predicates are always verified sequentially on a separate prover instance. "+
        "Default: "+strconv.FormatInt(int64(processors),10)
    v.numberOfParallelVerifiers,known=sourceDirectSiliconConfigIntOption(root,"numberOfParallelVerifiers",description,
        func()(sourceoption.Option[int32],bool){
            count,known:=sourceDirectConfigProcessorCount(w)
            if !known { return sourceoption.Option[int32]{},false }
            return sourceoption.Some(count),true
        })
    if !known { return nil,false }
    v.parallelizeBranches,known=sourceDirectSiliconConfigFalseFlag(root,"parallelizeBranches",
        "Verify different branches in parallel.")
    if !known { return nil,false }
    v.generateBlockMessages,known=sourceDirectSiliconConfigFalseFlag(root,"generateBlockMessages",
        "Generate a message whenever an execution path reaches a new block, a block fails, "+
        "or a path has finished")
    if !known { return nil,false }
    v.printTranslatedProgram,known=sourceDirectSiliconConfigFalseFlag(root,"printTranslatedProgram",
        "Print the final program that is going to be verified to stdout.")
    if !known { return nil,false }
    v.printMethodCFGs,known=sourceDirectSiliconConfigFalseFlag(root,"printMethodCFGs",
        "Print a DOT (Graphviz) representation of the CFG of each method to verify to "+
        "a file '<tempDirectory>/<methodName>.dot'.")
    if !known { return nil,false }
    v.logConfig,known=sourceDirectSiliconConfigStringOption(root,"logConfig",
        "Path to config file specifying SymbExLogger options",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    v.reportStateAfter,known=sourceDirectSiliconConfigIntOption(root,"reportStateAfter",
        "If Silicon makes no visible progress for approx. n seconds (e.g., because it is waiting for the "+
        "prover to answer a single query), report what it is currently working on, i.e., the statements, "+
        "expressions, and prover queries currently being processed and the branch conditions of the current "+
        "execution path. The report is issued via the reporter, at most once per period without progress. "+
        "Not supported in combination with --parallelizeBranches (default: disabled).",sourceDirectSiliconConfigIntAbsent)
    if !known { return nil,false }
    // Next original disableCatchingExceptions description demands the
    // actual Silicon.name module metadata, not an assumed literal.
    return v,true
}
