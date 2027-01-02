// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:319–326. Dormant named outer Check stage.
// No active verifier continuation is redirected here.
package gobra

import (
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

func (g *Gobra) performScopedTypeChecking(config frontend.Config,pkgInfo *frontend.PackageInfo,
    parseResults map[frontend.AbstractPackage]frontend.ParseResult,executor util.GobraExecutionContext,
    request *infocontext.ScopedCheckSourcesRequest,
) reporting.IntermediateVerifierResult[info.TypeInfo]{
    if !config.ShouldTypeCheck{
        return reporting.LeftVerifierResult[info.TypeInfo](reporting.Skipped)
    }
    // Real Check future followed by the original leftMap of source
    // verifier errors. Submission of this continuation is covered by
    // the actual outer request's parent producer tree.
    checked:=infocontext.CheckScopedSource(config,frontend.RegularPackage{ID:pkgInfo.ID()},parseResults,executor,g.resolver,request)
    return reporting.IntermediateVerifierResult[info.TypeInfo]{
        Value:mapFutureWithProducerJoin(executor,checked.Value,func(res util.Either[[]reporting.VerifierError,info.TypeInfo])stepResult[info.TypeInfo]{
            if res.IsLeft{return stepResult[info.TypeInfo]{IsLeft:true,Left:reporting.NewFailure(res.Left)}}
            return stepResult[info.TypeInfo]{Right:res.Right}
        },request.ReserveGobraPipelineProducer),
    }
}
