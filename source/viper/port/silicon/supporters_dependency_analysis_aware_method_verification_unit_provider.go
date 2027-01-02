// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/supporters/DependencyAnalysisAwareMethodVerificationUnitProvider.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisAwareMethodVerificationUnitProvider is the trait
// DependencyAnalysisAwareMethodVerificationUnitProvider extends DefaultMethodVerificationUnitProvider { v: DependencyAnalysisAwareVerifier => }.
type DependencyAnalysisAwareMethodVerificationUnitProvider interface {
	DefaultMethodVerificationUnitProvider
	Is_DependencyAnalysisAwareMethodVerificationUnitProvider()
	MethodSupporter() MethodSupporter
}

// DependencyAnalysisAwareMethodVerificationUnitProviderBase holds the trait's concrete member.
type DependencyAnalysisAwareMethodVerificationUnitProviderBase struct {
	rt.SelfHolder
	dependencyAnalysisAwareMethodSupporter *DependencyAnalysisAwareMethodSupporterT
}

// InitDependencyAnalysisAwareMethodVerificationUnitProvider initialises the trait base.
func (b *DependencyAnalysisAwareMethodVerificationUnitProviderBase) InitDependencyAnalysisAwareMethodVerificationUnitProvider(self any) {
	b.InitSelf(self)
	v := self.(DependencyAnalysisAwareVerifier)
	x := &DependencyAnalysisAwareMethodSupporterT{daVerifier: v}
	x.InitMethodSupporter(x, v)
	b.dependencyAnalysisAwareMethodSupporter = x
}

func (b *DependencyAnalysisAwareMethodVerificationUnitProviderBase) Is_DependencyAnalysisAwareMethodVerificationUnitProvider() {
}

// MethodSupporter overrides DefaultMethodVerificationUnitProvider.methodSupporter.
func (b *DependencyAnalysisAwareMethodVerificationUnitProviderBase) MethodSupporter() MethodSupporter {
	return b.dependencyAnalysisAwareMethodSupporter
}

// DependencyAnalysisAwareMethodSupporterT is the private object DependencyAnalysisAwareMethodSupporter
// extends MethodSupporter.
type DependencyAnalysisAwareMethodSupporterT struct {
	MethodSupporterBase
	daVerifier DependencyAnalysisAwareVerifier // the self type v
}

// Verify is the VerificationUnit name of Verify2.
func (s *DependencyAnalysisAwareMethodSupporterT) Verify(sInit *State, method *silver.Method) []VerificationResult {
	return s.Verify2(sInit, method)
}

// Verify2 overrides MethodSupporter.verify.
func (s *DependencyAnalysisAwareMethodSupporterT) Verify2(sInit *State, method *silver.Method) []VerificationResult {
	v := s.daVerifier

	v.AddPreconditionNodes(method.Pres())

	result := s.MethodSupporterBase.Verify2(sInit, method)

	if method.Body().IsEmpty() {
		v.AddDependenciesForAbstractMember(method.Pres(), method.Posts())
	}

	for _, r := range result {
		v.AttachIntraproceduralResult(r, method)
	}

	return result
}
