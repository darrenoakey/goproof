// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:364–377. Dormant named selected Encode stage.
package gobra

import (
    "fmt"
    "time"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/backend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/reporting"
    "gobra-direct/translator"
    "gobra-direct/util"
)

// The actual parent transform continuation must pass its own returned
// Program and the same Check's remaining-stage configuration/request,
// under its existing parent producer reservation. No fabricated
// successful phase on parser failure/skip or backend terminal receipt.
// Encoding owns no separate frontend attribute queries; the synchronous
// operation still records interruption if its actual translator panics.
// This stage is not a whole-source semantic admission claim.
func (g *Gobra) performScopedViperEncoding(config frontend.Config,pkgInfo *frontend.PackageInfo,program *in.Program,
    request *infocontext.ScopedCheckSourcesRequest,
) reporting.IntermediateVerifierResult[backend.BackendVerifierTask]{
    if !config.ShouldViperEncode{return reporting.LeftVerifierResult[backend.BackendVerifierTask](reporting.Skipped)}
    if request==nil||!request.MatchesRemainingStageConfig(config)||request.Generation()==nil||request.Evidence()==nil{
        panic(in.ScopedLookupTableUnavailable{Stage:"source encoding request/config owner"})
    }
    op,open:=request.Evidence().Begin(info.ScopedRequestEncode)
    if !open{panic(in.ScopedLookupTableUnavailable{Stage:"source encoding request already sealed"})}
    start:=time.Now()
    res:=info.RunScopedRequestOperation(op,sourcebase.NewAttributeScope(),func(_ *sourcebase.AttributeScope)util.Either[[]reporting.VerifierError,backend.BackendVerifierTask]{
        return translator.ScopedSourceTranslate(program,pkgInfo,config)
    })
    logDebug(func()string{return fmt.Sprintf("Viper encoding done, took %ss",secondsSince(start))})
    if res.IsLeft{return reporting.LeftVerifierResult[backend.BackendVerifierTask](reporting.NewFailure(res.Left))}
    return reporting.RightVerifierResult(res.Right)
}
