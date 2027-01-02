// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/DependencyAnalysisAwareFunctionVerificationUnitProvider.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisAwareFunctionVerificationUnitProvider is the trait
// DependencyAnalysisAwareFunctionVerificationUnitProvider extends DefaultFunctionVerificationUnitProvider.
type DependencyAnalysisAwareFunctionVerificationUnitProvider interface {
	DefaultFunctionVerificationUnitProvider
	Is_DependencyAnalysisAwareFunctionVerificationUnitProvider()
	FunctionsSupporter() FunctionsSupporter
}

// DependencyAnalysisAwareFunctionVerificationUnitProviderBase holds the trait's concrete member.
type DependencyAnalysisAwareFunctionVerificationUnitProviderBase struct {
	rt.SelfHolder
	dependencyAnalysisAwareFunctionSupporter *DependencyAnalysisAwareFunctionSupporterT
}

// InitDependencyAnalysisAwareFunctionVerificationUnitProvider initialises the trait base.
func (b *DependencyAnalysisAwareFunctionVerificationUnitProviderBase) InitDependencyAnalysisAwareFunctionVerificationUnitProvider(self any) {
	b.InitSelf(self)
	v := self.(DependencyAnalysisAwareVerifier)
	x := &DependencyAnalysisAwareFunctionSupporterT{daVerifier: v}
	x.InitFunctionsSupporter(x, v)
	b.dependencyAnalysisAwareFunctionSupporter = x
}

func (b *DependencyAnalysisAwareFunctionVerificationUnitProviderBase) Is_DependencyAnalysisAwareFunctionVerificationUnitProvider() {
}

// FunctionsSupporter overrides DefaultFunctionVerificationUnitProvider.functionsSupporter.
func (b *DependencyAnalysisAwareFunctionVerificationUnitProviderBase) FunctionsSupporter() FunctionsSupporter {
	return b.dependencyAnalysisAwareFunctionSupporter
}

// DependencyAnalysisAwareFunctionSupporterT is the object DependencyAnalysisAwareFunctionSupporter
// extends FunctionsSupporter.
type DependencyAnalysisAwareFunctionSupporterT struct {
	FunctionsSupporterBase
	daVerifier DependencyAnalysisAwareVerifier // the self type v
}

// HandleFunction overrides FunctionsSupporter.handleFunction.
func (s *DependencyAnalysisAwareFunctionSupporterT) HandleFunction(sInit *State, function *silver.Function) VerificationResult {
	v := s.daVerifier

	v.AddPreconditionNodes(function.Pres())

	result := s.FunctionsSupporterBase.handleFunction(sInit, function)

	if function.Body().IsEmpty() {
		v.Decider().(DependencyAnalysisAwareDecider).GetDependencyAnalyzer().SetAxiomNodes(v.AxiomNodeRegistry().Current())
		v.AddDependenciesForAbstractMember(function.Pres(), function.Posts())
	}

	v.AttachIntraproceduralResult(result, function)

	return result
}

// EmitAndRecordFunctionAxioms overrides FunctionsSupporter.emitAndRecordFunctionAxioms.
func (s *DependencyAnalysisAwareFunctionSupporterT) EmitAndRecordFunctionAxioms(axioms ...rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) {
	var cleanAxiom []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
	for _, a := range axioms {
		cleanAxiom = append(cleanAxiom, rt.T2(functionDataReplaceAnalysisLabels(a.F1), a.F2))
	}
	s.daVerifier.Decider().Prover().AssumeAxiomsWithAnalysisInfo(InsertionOrderedSetObj_Apply4[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]](cleanAxiom), "Function axioms")

	prev := s.EmittedFunctionAxiomsWithInfo()
	s.SetEmittedFunctionAxiomsWithInfo(rt.Concat(prev, cleanAxiom))
}

// EmitAxiomsAfterVerification overrides FunctionsSupporter.emitAxiomsAfterVerification.
func (s *DependencyAnalysisAwareFunctionSupporterT) EmitAxiomsAfterVerification(sink ProverLike) {
	sink.AssumeAxiomsWithAnalysisInfo(InsertionOrderedSetObj_Apply4[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]](s.EmittedFunctionAxiomsWithInfo()), "Function axioms")
}
