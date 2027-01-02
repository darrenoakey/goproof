// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:345–362. Dormant named stage; no public
// verifier continuation is redirected to this method.
package gobra

import (
    "fmt"
    "time"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/ast/ast_internal/transform"
    "gobra-direct/frontend"
    "gobra-direct/reporting"
    contextmessages "gobra-direct/reporting/context_messages"
)

type scopedInternalTransformUnavailable struct{stage string}
func (e scopedInternalTransformUnavailable) Error()string{
    return "scoped internal transform source unavailable: "+e.stage
}

// The actual future scoped Desugar continuation must supply its result
// and its original request's remaining-stage Config under an open parent
// Gobra producer reservation. This synchronous method does not invent a
// request operation, join or source completion receipt. The Config check
// validates the existing reporter/task plus producer binding; it is not
// itself a proof of the eventual caller's same-request Program provenance.
func (g *Gobra) performScopedInternalTransformations(config frontend.Config,pkgInfo *frontend.PackageInfo,program *in.Program) reporting.IntermediateVerifierResult[*in.Program]{
    if config.ScopedGobraProducerJoin()==nil{
        panic(scopedInternalTransformUnavailable{"remaining-stage producer owner"})
    }
    start:=time.Now()
    result,known:=transform.ScopedSourceInternalTransforms(program,config.CheckOverflows)
    if !known{panic(scopedInternalTransformUnavailable{"typed transformation fold"})}
    logDebug(func()string{return fmt.Sprintf("internal transformations done, took %ss",secondsSince(start))})

    // Actual retained source Map.apply after transformation and debug.
    sources:=config.RequireScopedSourcePackageInputs(pkgInfo)
    names:=make([]string,len(sources))
    for i,source:=range sources{names[i]=source.Name()}
    config.Reporter.Report(contextmessages.NewAppliedInternalTransformsMessage(names,func()*in.Program{return result}))
    return reporting.RightVerifierResult(result)
}
