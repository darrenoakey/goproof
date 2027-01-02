// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// six consecutive option declarations through stateConsolidationMode.
// Actual closed source enum owners and retained converters only.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)

type sourceDirectSiliconConfigEnumOptions struct {
    previous *sourceDirectSiliconConfigProverOptions
    moreJoins *scallop.SourceScallopOption[*rt.EnumValue]
    exhaleModeOption,exhaleModeOptionQP *scallop.SourceScallopOption[ExhaleMode]
    unsafeWildcardOptimization *scallop.SourceScallopOption[bool]
    numberOfErrorsToReport *scallop.SourceScallopOption[int32]
    stateConsolidationMode *scallop.SourceScallopOption[*rt.EnumValue]
}

func sourceDirectSiliconConfigEnumOption(root *scallop.SourceScallopRoot,kind,name,prefix string,defaultIndex int,w *sourceDirectConfigEnumWitness) (*scallop.SourceScallopOption[*rt.EnumValue],bool) {
    m,known:=sourceDirectConfigEnumAccess(kind,w)
    if !known { return nil,false }
    description,known:=m.sourceHelpText()
    if !known { return nil,false }
    // Description's original eager source helpText precedes typed
    // converter construction; default is by-name independent demand.
    conv,known:=scallop.SourceScallopSingleConverter[*rt.EnumValue](
        func(text string)(*rt.EnumValue,bool){return sourceDirectConfigEnumConvert(kind,w,text)},
    )
    if !known { return nil,false }
    return scallop.SourceScallopExplicitOption(root,name,0,prefix+description,
        func()(sourceoption.Option[*rt.EnumValue],bool){
            m,known:=sourceDirectConfigEnumAccess(kind,w)
            if !known { return sourceoption.Option[*rt.EnumValue]{},false }
            v,known:=m.sourceField(defaultIndex)
            if !known { return sourceoption.Option[*rt.EnumValue]{},false }
            return sourceoption.Some(v),true
        },
        func(*rt.EnumValue)(bool,bool){return true,true},
        false,"arg",false,true,conv)
}

func newSourceDirectSiliconConfigEnumOptions(previous *sourceDirectSiliconConfigProverOptions,join,state *sourceDirectConfigEnumWitness) (*sourceDirectSiliconConfigEnumOptions,bool) {
    if previous==nil || previous.moreCompleteExhale==nil || !join.known() || !state.known() {
        return nil,false
    }
    root:=previous.root()
    if root==nil || !root.Known() { return nil,false }
    converters:=previous.previous.previous.previous.previous.converters
    if converters==nil || converters.exhaleMode==nil { return nil,false }
    v:=&sourceDirectSiliconConfigEnumOptions{previous:previous}
    var known bool
    // Original maskHeapMode/simplifyOnConsume lazy vals not forced.
    v.moreJoins,known=sourceDirectSiliconConfigEnumOption(root,"JoinMode","moreJoins",
        "Decides when to join branches. Options are:\n",0,join)
    if !known { return nil,false }
    v.exhaleModeOption,known=scallop.SourceScallopExplicitOption(root,"exhaleMode",0,
        "Exhale mode. Options are 0 (greedy, default), 1 (more complete exhale), 2 (more complete exhale on demand).",
        func()(sourceoption.Option[ExhaleMode],bool){return sourceoption.None[ExhaleMode](),true},
        func(ExhaleMode)(bool,bool){return true,true},false,"arg",false,true,converters.exhaleMode)
    if !known { return nil,false }
    v.exhaleModeOptionQP,known=scallop.SourceScallopExplicitOption(root,"exhaleModeQP",0,
        "Exhale mode for quantified permissions. Options are 0 (greedy), "+
        "1 (standard complete exhale, default), 2 (greedy, retrying with the complete exhale on failure). "+
        "The greedy modes also enable tag- and original-condition-based merging of quantified chunks "+
        "during state consolidation.",
        func()(sourceoption.Option[ExhaleMode],bool){return sourceoption.None[ExhaleMode](),true},
        func(ExhaleMode)(bool,bool){return true,true},false,"arg",false,true,converters.exhaleMode)
    if !known { return nil,false }
    // Original exhaleMode and exhaleModeQP lazy vals not forced here.
    v.unsafeWildcardOptimization,known=sourceDirectSiliconConfigFalseFlag(root,"unsafeWildcardOptimization",
        "Simplify wildcard terms in a way that is very very rarely unsafe. See Silicon PR #756 for details.")
    if !known { return nil,false }
    v.numberOfErrorsToReport,known=sourceDirectSiliconConfigIntOption(root,"numberOfErrorsToReport",
        "Number of errors per member before the verifier stops. If this number is set to 0, all errors are reported.",
        sourceDirectSiliconConfigIntDefault(1))
    if !known { return nil,false }
    v.stateConsolidationMode,known=sourceDirectSiliconConfigEnumOption(root,"StateConsolidationMode","stateConsolidationMode",
        "One of the following modes:\n",1,state)
    if !known { return nil,false }
    // Next original availableProcessors physical Runtime owner held.
    return v,true
}
