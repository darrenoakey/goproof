// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:211–232. Actual dormant body of the source
// verification for-comprehension. No public verifier selects this.
package gobra

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/backend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

// The future actual outer config continuation supplies finalConfig and
// its own request allocated by the named source assembly, while holding
// the parent Gobra producer reservation. No result is fabricated from
// a cache key, guessed owner or external callback. This is the actual
// source intermediate verification result, NOT the outer admission,
// actual task-finished report, backend-inner stop/stream terminal receipt,
// or request Seal. The outer owner must remain dormant until those
// boundaries and the remaining whole source are established.
func (g *Gobra) performScopedParsingThroughVerification(finalConfig frontend.Config,pkgInfo *frontend.PackageInfo,
    executor util.GobraExecutionContext,request *infocontext.ScopedCheckSourcesRequest,
    terminal *backend.ScopedBackendTerminalTracker,trace *scopedSourcePipelineTrace,
) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
    if request==nil||terminal==nil||trace==nil{panic("scoped verification body requires its actual request and backend tracker")}
    reserve:=request.ReserveGobraPipelineProducer
    setLogLevel(finalConfig)
    trace.enter(scopedSourceParse)
    parsing:=g.performParsingWithProducerJoin(finalConfig,pkgInfo,executor,reserve)
    return scopedPipelineFlatMapUnlessAborted(executor,finalConfig,parsing,trace,scopedSourceParse,scopedSourceAfterParse,
        func(parseResults map[frontend.AbstractPackage]frontend.ParseResult) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
            trace.enter(scopedSourceCheck)
            checking:=g.performScopedTypeChecking(finalConfig,pkgInfo,parseResults,executor,request)
            return scopedPipelineFlatMapUnlessAborted(executor,finalConfig,checking,trace,scopedSourceCheck,scopedSourceAfterCheck,
                func(owner info.TypeInfo) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
                    // This is the actual Right value of this Check's source
                    // future, not a second factory/cache call. Bind the
                    // remaining-stage task/producer Config only here.
                    remainingConfig:=request.ConfigForRemainingStages(finalConfig)
                    trace.enter(scopedSourceDesugar)
                    desugaring:=g.performScopedDesugaring(remainingConfig,owner,request)
                    return scopedPipelineFlatMapUnlessAborted(executor,remainingConfig,desugaring,trace,scopedSourceDesugar,scopedSourceAfterDesugar,
                        func(program *in.Program) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
                            trace.enter(scopedSourceTransform)
                            transformations:=g.performScopedInternalTransformations(remainingConfig,pkgInfo,program)
                            return scopedPipelineFlatMapUnlessAborted(executor,remainingConfig,transformations,trace,scopedSourceTransform,scopedSourceAfterTransform,
                                func(transformed *in.Program) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
                                    trace.enter(scopedSourceEncode)
                                    encoding:=g.performScopedViperEncoding(remainingConfig,pkgInfo,transformed,request)
                                    return scopedPipelineFlatMapUnlessAborted(executor,remainingConfig,encoding,trace,scopedSourceEncode,scopedSourceAfterEncode,
                                        func(viperTask backend.BackendVerifierTask) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
                                            // Actual source backend dispatch/backtranslation
                                            // and two recovery continuations use the same
                                            // remaining-stage producer and Stats binding.
                                            trace.enter(scopedSourceVerify)
                                            verification:=g.performVerificationWithNativeTerminal(remainingConfig,pkgInfo,viperTask,executor,nil,terminal)
                                            trace.bindVerifyFuture(verification)
                                            return verification
                                        },reserve)
                                },reserve)
                        },reserve)
                },reserve)
        },reserve)
}
