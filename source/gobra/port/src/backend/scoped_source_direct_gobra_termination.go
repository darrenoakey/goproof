// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Original Gobra baa53cce util/GobraExecutionContext.scala 0dc9c9cf.
// Actual inherited source termination, time and assertion owners only.
package backend

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/server/core"
)

type sourceGobraTerminationEffects struct {
    currentTimeMillis func()(int64,bool)
    termination *core.ScopedSourceVerificationTerminationEffects
    predefModule func()bool
    assert func(bool)(sourceoption.Option[any],bool)
}

func sourceGobraTerminateAndAssertInexistanceOfTimeout(x *sourceDefaultGobraExecutionContext,w *sourceGobraTerminationEffects)(sourceoption.Option[any],bool) {
    var no sourceoption.Option[any]
    if !x.known() || w==nil || w.currentTimeMillis==nil { return no,false }
    const timeoutMs int32=1000
    start,known:=w.currentTimeMillis()
    if !known { return no,false }
    // Original Int product widened to Long at terminate(Long).
    thrown,known:=x.base.SourceTerminate(int64(10*timeoutMs),w.termination)
    thrown,known=core.ScopedSourceTerminationOutcome(thrown,known,w.termination)
    if !known || thrown.IsDefined() { return thrown,known }
    end,known:=w.currentTimeMillis()
    if !known { return no,false }
    terminateDurationMs:=end-start
    if w.predefModule==nil || !w.predefModule() || w.assert==nil { return no,false }
    thrown,known=w.assert(terminateDurationMs<int64(timeoutMs))
    return core.ScopedSourceTerminationOutcome(thrown,known,w.termination)
}
