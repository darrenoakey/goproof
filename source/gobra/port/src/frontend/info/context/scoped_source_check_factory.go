// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Info.scala:327–337, context Check source.
// Dormant named assembly: no ordinary Check or verifier calls these entries.
package context

import (
    "sync"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

// One retained generation for this actual immutable constructor assembly,
// not per request, package or cache miss. Like the source Info cache owner,
// this namespace persists across requests; FlushCache clears its entries,
// not the constructor identity. No construction occurs during package init.
var scopedSourceCheckGeneration=sync.OnceValue(func()*scopedTypeInfoGeneration{
    return newScopedTypeInfoGeneration(implementation.NewScopedSourceTypeInfoImpl)
})

// The future exact outer verification owner creates its request from this
// named assembly once, before its actual producer tree begins. The caller
// must declare the real requested phases; no required mask is guessed.
func NewScopedSourceCheckRequest(required info.ScopedRequestPhase)*ScopedCheckSourcesRequest{
    generation:=scopedSourceCheckGeneration()
    return NewScopedCheckSourcesRequest(required,generation.id)
}

// The actual named verification suite root owns this separate
// conditional source-policy request before getAndMergeInFileConfig.
// The existing explicit-mask Check factory remains available unchanged.
func NewScopedSourcePipelineRequest()*ScopedCheckSourcesRequest{
    generation:=scopedSourceCheckGeneration()
    return &ScopedCheckSourcesRequest{evidence:info.NewScopedSourcePipelineEvidence(),generation:generation.id}
}

// Actual named Check root; uses the existing scoped Context/TaskManager,
// producer joins, cache, dependency partition and source reports. It
// accepts no replacement factory or callback. Actual same-request success
// provenance is the Right value of this returned source future, not merely
// the generation or a later queried cache entry.
func CheckScopedSource(config frontend.Config,abstractPackage frontend.AbstractPackage,
    parseResults map[frontend.AbstractPackage]frontend.ParseResult,executor util.GobraExecutionContext,
    resolver frontend.PackageResolver,request *ScopedCheckSourcesRequest,
) util.EitherT[[]reporting.VerifierError,info.TypeInfo]{
    generation:=scopedSourceCheckGeneration()
    return checkScoped(config,abstractPackage,parseResults,executor,resolver,request,generation)
}
