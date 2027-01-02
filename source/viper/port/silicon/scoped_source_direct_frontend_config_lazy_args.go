// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb:
// outputProverLog and proverArgs lazy vals. Same completed source owner
// and actual Scallop option objects; no log/solver/path operation.
package silicon

import "gobra-direct/viper/deps/sourceoption"

func(o *sourceDirectSiliconConfigOwner) sourceOutputProverLog()(bool,bool) {
    if !o.sourceComplete() || o.validations.executable==nil { return false,false }
    return o.outputProverLog.GetQualified(func()(bool,bool){
        // Original short circuit: enableTempDirectory.isSupplied before
        // rawProverLogFile.isSupplied; never inspect the second on true.
        supplied,known:=o.validations.timeout.enableTempDirectory.IsSupplied()
        if !known { return false,false }
        if !supplied {
            supplied,known=o.validations.executable.rawProverLogFile.IsSupplied()
            if !known { return false,false }
        }
        o.outputProverLogKnown=true
        return supplied,true
    },func(bool)bool{return o.outputProverLogKnown})
}

func(o *sourceDirectSiliconConfigOwner) sourceProverArgs()(sourceoption.Option[string],bool) {
    if !o.sourceComplete() || o.validations.executable==nil { return sourceoption.Option[string]{},false }
    // Original rawProverArgs.toOption: preserve the source Option itself.
    return o.proverArgs.GetQualified(func()(sourceoption.Option[string],bool){
        return o.validations.executable.rawProverArgs.ToOption()
    },func(value sourceoption.Option[string])bool{return value.Known()})
}

// Original inherited exit def and current error var getter, on the
// same completed constructor's actual Silver superclass owner.
func(o *sourceDirectSiliconConfigOwner) sourceExit()(bool,bool) {
    if !o.sourceComplete() { return false,false }
    return o.base.ScopedSiliconSourceExit()
}
func(o *sourceDirectSiliconConfigOwner) sourceError()(sourceoption.Option[string],bool) {
    if !o.sourceComplete() { return sourceoption.Option[string]{},false }
    return o.base.ScopedSiliconSourceError()
}
