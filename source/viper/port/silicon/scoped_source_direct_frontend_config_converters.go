// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original Silicon Config.scala f6a8ac73, blob 7d9c58fb,
// ordered eager converter prefix after SilFrontendConfig superclass.
// Dormant source prerequisite: no full Config owner or selected dispatch.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/scala21318treeseqmap"
)

type sourceDirectSiliconConfigConverterPrefix struct {
    smtlibOptions *scallop.SourceScallopConverter[*scala21318treeseqmap.ConfigTreeSeqMap]
    assertionMode *scallop.SourceScallopConverter[AssertionMode]
    exhaleMode *scallop.SourceScallopConverter[ExhaleMode]
}

// Call only at the original subclass prefix, after the original superclass
// has returned. No saturation converter or later option is constructed here.
// The owning Config constructor and physical effects remain unbound.
func newSourceDirectSiliconConfigConverterPrefix() (*sourceDirectSiliconConfigConverterPrefix,bool) {
    v:=&sourceDirectSiliconConfigConverterPrefix{}
    var known bool
    v.smtlibOptions,known=scallop.SourceSiliconConfigOptionsConverter()
    if !known { return nil,false }
    v.assertionMode,known=scallop.SourceSiliconAssertionModeConverter[AssertionMode](
        func()(AssertionMode,bool){
            if AssertionModeObj==nil || PushPop==nil || AssertionModeObj.PushPop!=PushPop { return nil,false }
            return AssertionModeObj.PushPop,true
        },
        func()(AssertionMode,bool){
            if AssertionModeObj==nil || SoftConstraints==nil || AssertionModeObj.SoftConstraints!=SoftConstraints { return nil,false }
            return AssertionModeObj.SoftConstraints,true
        },
    )
    if !known { return nil,false }
    v.exhaleMode,known=scallop.SourceSiliconExhaleModeConverter[ExhaleMode](
        func()(ExhaleMode,bool){
            if ExhaleModeObj==nil || Greedy==nil || ExhaleModeObj.Greedy!=Greedy { return nil,false }
            return ExhaleModeObj.Greedy,true
        },
        func()(ExhaleMode,bool){
            if ExhaleModeObj==nil || MoreComplete==nil || ExhaleModeObj.MoreComplete!=MoreComplete { return nil,false }
            return ExhaleModeObj.MoreComplete,true
        },
        func()(ExhaleMode,bool){
            if ExhaleModeObj==nil || MoreCompleteOnDemand==nil || ExhaleModeObj.MoreCompleteOnDemand!=MoreCompleteOnDemand { return nil,false }
            return ExhaleModeObj.MoreCompleteOnDemand,true
        },
    )
    if !known { return nil,false }
    return v,true
}
