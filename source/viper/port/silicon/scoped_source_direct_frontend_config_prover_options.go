// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb and
// package.scala 374728af: Map type/value alias is TreeSeqMap, not
// scala.collection.immutable.Map (logger explicitly Predef.Map).
// Selected option prefix only; actual map/solver operation not invoked.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)

type sourceDirectSiliconConfigProverOptions struct {
    previous *sourceDirectSiliconConfigExecutableOptions
    proverConfigArgs *scallop.SourceScallopOption[*scala21318treeseqmap.ConfigTreeSeqMap]
    assertionMode *scallop.SourceScallopOption[AssertionMode]
    splitTimeout *scallop.SourceScallopOption[int32]
    disableValueMapCaching,disableISCTriggers,disableChunkOrderHeuristics *scallop.SourceScallopOption[bool]
    enablePredicateTriggersOnInhale,disableCaches,disableFunctionUnfoldTrigger *scallop.SourceScallopOption[bool]
    moreCompleteExhale *scallop.SourceScallopOption[bool]
    maskHeapMode,simplifyOnConsume rt.Lazy[*scallop.SourceScallopOption[bool]]
    maskHeapModeOwner,simplifyOnConsumeOwner *scallop.SourceScallopOption[bool]
}

func (v *sourceDirectSiliconConfigProverOptions) root() *scallop.SourceScallopRoot {
    if v==nil || v.previous==nil || v.previous.previous==nil ||
        v.previous.previous.previous==nil || v.previous.previous.previous.previous==nil {
        return nil
    }
    return v.previous.previous.previous.previous.root
}

// Original package Map alias / companion access must be bound by the
// actual source owner, not a native replacement. Callback runs only at
// the original by-name default demand.
func newSourceDirectSiliconConfigProverOptions(previous *sourceDirectSiliconConfigExecutableOptions,mapCompanion func()bool) (*sourceDirectSiliconConfigProverOptions,bool) {
    if previous==nil || previous.rawProverArgs==nil || mapCompanion==nil { return nil,false }
    v:=&sourceDirectSiliconConfigProverOptions{previous:previous}
    root:=v.root()
    if root==nil || !root.Known() { return nil,false }
    converters:=previous.previous.previous.previous.converters
    if converters==nil || converters.smtlibOptions==nil || converters.assertionMode==nil {
        return nil,false
    }
    var known bool
    v.proverConfigArgs,known=scallop.SourceScallopExplicitOption(root,"proverConfigArgs",0,
        "Configuration options which should be forwarded to the prover. "+
        "The expected format is \"<key>=<val> <key>=<val> ... <key>=<val>\", "+
        "excluding the quotation marks. "+
        "The configuration options given here will override those from Silicon's prover preamble.",
        func()(sourceoption.Option[*scala21318treeseqmap.ConfigTreeSeqMap],bool){
            if !mapCompanion() { return sourceoption.Option[*scala21318treeseqmap.ConfigTreeSeqMap]{},false }
            // Actual Map() = TreeSeqMap.apply(empty varargs), fresh
            // Builder result. Keep the existing typed converter/cache.
            m,known:=scala21318treeseqmap.SourceConfigEmptyLiteralMap()
            if !known { return sourceoption.Option[*scala21318treeseqmap.ConfigTreeSeqMap]{},false }
            return sourceoption.Some(m),true
        },
        func(*scala21318treeseqmap.ConfigTreeSeqMap)(bool,bool){return true,true},
        false,"arg",false,true,converters.smtlibOptions)
    if !known { return nil,false }
    // Original proverTimeout/useFlyweight are lazy, not forced here.
    v.assertionMode,known=scallop.SourceScallopExplicitOption(root,"assertionMode",0,
        "Determines how assertion checks are encoded in SMTLIB. Options are "+
        "'pp' (push-pop) and 'sc' (soft constraints) (default: pp).",
        func()(sourceoption.Option[AssertionMode],bool){
            if AssertionModeObj==nil || PushPop==nil || AssertionModeObj.PushPop!=PushPop {
                return sourceoption.Option[AssertionMode]{},false
            }
            return sourceoption.Some[AssertionMode](AssertionModeObj.PushPop),true
        },
        func(AssertionMode)(bool,bool){return true,true},
        false,"arg",false,true,converters.assertionMode)
    if !known { return nil,false }
    v.splitTimeout,known=sourceDirectSiliconConfigIntOption(root,"qpSplitTimeout",
        "Timeout (in ms) used by QP's split algorithm when 1) checking if a chunk "+
        "holds no further permissions, and 2) checking if sufficiently many "+
        "permissions have already been split off.",sourceDirectSiliconConfigIntDefault(500))
    if !known { return nil,false }
    v.disableValueMapCaching,known=sourceDirectSiliconConfigFalseFlag(root,"disableValueMapCaching",
        "Disable caching of value maps (context: iterated separating conjunctions).")
    if !known { return nil,false }
    v.disableISCTriggers,known=sourceDirectSiliconConfigFalseFlag(root,"disableISCTriggers",
        "Don't pick triggers for quantifiers, let the SMT solver do it "+
        "(context: iterated separating conjunctions).")
    if !known { return nil,false }
    v.disableChunkOrderHeuristics,known=sourceDirectSiliconConfigFalseFlag(root,"disableChunkOrderHeuristics",
        "Disable heuristic ordering of quantified chunks "+
        "(context: iterated separating conjunctions).")
    if !known { return nil,false }
    v.enablePredicateTriggersOnInhale,known=sourceDirectSiliconConfigFalseFlag(root,"enablePredicateTriggersOnInhale",
        "Emit predicate-based function trigger on each inhale of a "+
        "predicate instance (context: heap-dependent functions).")
    if !known { return nil,false }
    v.disableCaches,known=sourceDirectSiliconConfigFalseFlag(root,"disableCaches",
        "Disables various caches in Silicon's state.")
    if !known { return nil,false }
    v.disableFunctionUnfoldTrigger,known=sourceDirectSiliconConfigFalseFlag(root,"disableFunctionUnfoldTrigger",
        "Disables automatic triggering of function definitions when unfolding predicates they depend on.")
    if !known { return nil,false }
    v.moreCompleteExhale,known=sourceDirectSiliconConfigFalseFlag(root,"enableMoreCompleteExhale",
        "Warning: This option is deprecated. "+
        "Please use 'exhaleMode' instead. "+
        "Enables a more complete exhale version.")
    if !known { return nil,false }
    // Original two lazy opt definitions are not registered eagerly.
    // The next moreJoins needs actual Scala Enumeration source.
    return v,true
}

func(v *sourceDirectSiliconConfigProverOptions) sourceMaskHeapMode() (*scallop.SourceScallopOption[bool],bool) {
    root:=v.root()
    if root==nil || !root.Known() { return nil,false }
    return v.maskHeapMode.GetQualified(func()(*scallop.SourceScallopOption[bool],bool){
        option,known:=sourceDirectSiliconConfigFalseFlag(root,"maskHeapMode",
            "Use total heap encoding with mask and heap maps")
        if !known { return nil,false }
        v.maskHeapModeOwner=option
        return option,true
    },func(option *scallop.SourceScallopOption[bool])bool{
        return option!=nil && option==v.maskHeapModeOwner
    })
}

func(v *sourceDirectSiliconConfigProverOptions) sourceSimplifyOnConsume() (*scallop.SourceScallopOption[bool],bool) {
    root:=v.root()
    if root==nil || !root.Known() { return nil,false }
    return v.simplifyOnConsume.GetQualified(func()(*scallop.SourceScallopOption[bool],bool){
        option,known:=sourceDirectSiliconConfigFalseFlag(root,"simplifyOnConsume",
            "Simplify mask on consume in maskHeapMode")
        if !known { return nil,false }
        v.simplifyOnConsumeOwner=option
        return option,true
    },func(option *scallop.SourceScallopOption[bool])bool{
        return option!=nil && option==v.simplifyOnConsumeOwner
    })
}
