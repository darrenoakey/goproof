// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// rawZ3Exe/rawCvc5Exe/rawProverLogFile/rawProverArgs declarations.
// Exact companion metadata sources Z3ProverStdIO.scala dffa32d5 and
// CVC5ProverStdIO.scala f89478c9. No executable lookup, environment
// reads, file/path operations, logging or solver invocation.
package silicon

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigExecutableOptions struct {
    previous *sourceDirectSiliconConfigTimeoutOptions
    rawZ3Exe,rawCvc5Exe *scallop.SourceScallopOption[string]
    defaultRawProverLogFile,proverLogFileExtension string
    rawProverLogFile *scallop.SourceScallopOption[ConfigValue[string]]
    rawProverArgs *scallop.SourceScallopOption[string]
}

func sourceDirectSiliconConfigStringAbsent() (sourceoption.Option[string],bool) {
    return sourceoption.None[string](),true
}

// Companion access must be the actual selected source module providers.
// Only their retained exeEnvironmentalVariable metadata is demanded.
func newSourceDirectSiliconConfigExecutableOptions(previous *sourceDirectSiliconConfigTimeoutOptions,z3,cvc5 *sourceStdIOProverModuleWitness) (*sourceDirectSiliconConfigExecutableOptions,bool) {
    if previous==nil || previous.enableTempDirectory==nil ||
        previous.previous==nil || previous.previous.previous==nil ||
        previous.previous.previous.root==nil || !previous.previous.previous.root.Known() ||
        !z3.known() || !cvc5.known() {
        return nil,false
    }
    root:=previous.previous.previous.root
    v:=&sourceDirectSiliconConfigExecutableOptions{previous:previous}
    z3Module,known:=sourceStdIOProverModuleValue("Z3",z3)
    if !known || !sourceStdIOProverModuleKnown(z3Module) { return nil,false }
    v.rawZ3Exe,known=sourceDirectSiliconConfigStringOption(root,"z3Exe",
        "Z3 executable. The environment variable "+z3Module.environment+
        " can also be used to specify the path of the executable.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    // Original z3Exe is lazy, not forced by construction.
    cvc5Module,known:=sourceStdIOProverModuleValue("cvc5",cvc5)
    if !known || !sourceStdIOProverModuleKnown(cvc5Module) { return nil,false }
    v.rawCvc5Exe,known=sourceDirectSiliconConfigStringOption(root,"cvc5Exe",
        "cvc5 executable. The environment variable "+cvc5Module.environment+
        " can also be used to specify the path of the executable.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    // Original cvc5Exe lazy value remains unforced. The two following
    // immutable strings are initialized before rawProverLogFile.
    v.defaultRawProverLogFile="logfile"
    v.proverLogFileExtension="smt2"
    conv,known:=scallop.SourceScallopSingleConverter[ConfigValue[string]](
        func(s string)(ConfigValue[string],bool){
            if !utf8.ValidString(s) { return nil,false }
            // Original selected UserValue case-class constructor only.
            return NewUserValue(s),true
        },
    )
    if !known { return nil,false }
    v.rawProverLogFile,known=scallop.SourceScallopExplicitOption(root,"proverLogFile",0,
        "Log file containing the interaction with the prover, "+
        "extension "+v.proverLogFileExtension+" will be appended. "+
        "(default: <tempDirectory>/"+v.defaultRawProverLogFile+"."+v.proverLogFileExtension+")",
        func()(sourceoption.Option[ConfigValue[string]],bool){
            // Original by-name Some(DefaultValue(...)) fresh case-class
            // value; no path interpretation or log operation.
            return sourceoption.Some[ConfigValue[string]](NewDefaultValue(v.defaultRawProverLogFile)),true
        },
        func(ConfigValue[string])(bool,bool){return true,true},
        false,"arg",false,true,conv)
    if !known { return nil,false }
    v.rawProverArgs,known=sourceDirectSiliconConfigStringOption(root,"proverArgs",
        "Command-line arguments which should be forwarded to the prover. "+
        "The expected format is \"<opt> <opt> ... <opt>\", excluding the quotation marks.",sourceDirectSiliconConfigStringAbsent)
    if !known { return nil,false }
    // Original lazy proverArgs is unforced. Next proverConfigArgs needs
    // the actual generic Map default alongside the selected converter.
    return v,true
}
