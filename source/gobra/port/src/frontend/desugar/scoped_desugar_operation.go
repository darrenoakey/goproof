// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Desugar.scala:39–83. Dormant synchronous operation root;
// no public ordinary or outer verifier path selects this yet.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/frontend/sourcebase"
)

// ScopedSourceDesugar is a real operation around the scoped original source
// body, not a wrapper around ordinary Desugar. The future outer Check
// continuation must provide its actual returned owner, its exact request
// and paired remaining-stage Config. A generation is an assembly identity,
// not evidence that an arbitrary TypeInfo was returned for this request.
// Scope belongs only to this synchronous operation, including every foreign
// query. RunScopedRequestOperation records evidence and actual completion
// even if an attribution or source operation panics.
func ScopedSourceDesugar(config frontend.Config,ti info.TypeInfo,request *infocontext.ScopedCheckSourcesRequest) *in.Program {
    if !request.MatchesRemainingStageConfig(config)||request.Generation()==nil||request.Evidence()==nil{
        panic(scopedLoweringAttributionUnavailable{stage:"Desugar request/config owner"})
    }
    op,open:=request.Evidence().Begin(info.ScopedRequestDesugar)
    if !open{panic(scopedLoweringAttributionUnavailable{stage:"Desugar request already sealed"})}
    return info.RunScopedRequestOperation(op,sourcebase.NewAttributeScope(),func(s *sourcebase.AttributeScope)*in.Program{
        a:=&scopedLoweringAttribution{scope:s,generation:request.Generation()}
        // The real scoped root queries validate the supplied owner and all
        // transitive source operands before accessing their retained state.
        // This body performs its own source technical evidence check before
        // publishing the actual lazy DesugaredMessage.
        return desugarWithAttribution(config,ti,a)
    })
}
