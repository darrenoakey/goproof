// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:328–339. Dormant named outer Desugar stage.
package gobra

import (
    "fmt"
    "time"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend"
    "gobra-direct/frontend/desugar"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/reporting"
)

// The actual future Check continuation supplies its exact successful
// result and request, under its parent producer reservation. This is
// not selected by the ordinary verifier and does not construct a request,
// substitute cached result provenance or force any completion.
func (g *Gobra) performScopedDesugaring(config frontend.Config,ti info.TypeInfo,request *infocontext.ScopedCheckSourcesRequest) reporting.IntermediateVerifierResult[*in.Program]{
    if !config.ShouldDesugar{
        return reporting.LeftVerifierResult[*in.Program](reporting.Skipped)
    }
    start:=time.Now()
    res:=reporting.RightVerifierResult(desugar.ScopedSourceDesugar(config,ti,request))
    logDebug(func()string{return fmt.Sprintf("desugaring done, took %ss",secondsSince(start))})
    return res
}
