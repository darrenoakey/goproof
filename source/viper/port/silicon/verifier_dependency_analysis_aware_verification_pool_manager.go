// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/verifier/DependencyAnalysisAwareVerificationPoolManager.scala

package silicon

import "gobra-direct/viper/rt"

// DependencyAnalysisAwareVerificationPoolManager is class DependencyAnalysisAwareVerificationPoolManager(mainVerifier: DependencyAnalysisAwareMainVerifier)
// extends VerificationPoolManager(mainVerifier), with `type Worker = DependencyAnalysisAwareWorkerVerifier`.
type DependencyAnalysisAwareVerificationPoolManager struct {
	VerificationPoolManagerBase
	dependencyAnalysisAwareMainVerifier *DependencyAnalysisAwareMainVerifier

	// Nested Scala object, which is initialised on first use
	dependencyAnalysisAwarePooledVerifiers rt.Lazy[*DependencyAnalysisAwarePooledVerifiersT]
}

func NewDependencyAnalysisAwareVerificationPoolManager(mainVerifier *DependencyAnalysisAwareMainVerifier) *DependencyAnalysisAwareVerificationPoolManager {
	x := &DependencyAnalysisAwareVerificationPoolManager{dependencyAnalysisAwareMainVerifier: mainVerifier}
	x.InitSelf(x)
	x.InitVerificationPoolManager(mainVerifier)
	return x
}

// CreateWorker returns a *DependencyAnalysisAwareWorkerVerifier.
func (x *DependencyAnalysisAwareVerificationPoolManager) CreateWorker() WorkerVerifier {
	return x.dependencyAnalysisAwareMainVerifier.CreateWorkerVerifier()
}

// PooledVerifiers returns the object DependencyAnalysisAwarePooledVerifiers, which is also a DependencyAnalysisProverHandler.
func (x *DependencyAnalysisAwareVerificationPoolManager) PooledVerifiers() DefaultPooledVerifiers {
	return x.dependencyAnalysisAwarePooledVerifiers.Get(func() *DependencyAnalysisAwarePooledVerifiersT {
		p := &DependencyAnalysisAwarePooledVerifiersT{dependencyAnalysisAwareMainVerifier: x.dependencyAnalysisAwareMainVerifier}
		p.InitSelf(p)
		p.InitDefaultPooledVerifiers(&x.VerificationPoolManagerBase)
		return p
	})
}

// DependencyAnalysisAwarePooledVerifiersT is the private object DependencyAnalysisAwarePooledVerifiers
// extends DefaultPooledVerifiers with DependencyAnalysisProverHandler; there is one instance per pool manager.
type DependencyAnalysisAwarePooledVerifiersT struct {
	DefaultPooledVerifiersBase
	dependencyAnalysisAwareMainVerifier *DependencyAnalysisAwareMainVerifier
}

func (*DependencyAnalysisAwarePooledVerifiersT) Is_DependencyAnalysisProverHandler() {}

func (p *DependencyAnalysisAwarePooledVerifiersT) AxiomNodeRegistry() *AxiomNodeRegistry {
	return p.dependencyAnalysisAwareMainVerifier.AxiomNodeRegistry()
}

func (p *DependencyAnalysisAwarePooledVerifiersT) Assume2(term Term, label rt.Option[string]) {
	p.poolManager.foreachWorker(func(w WorkerVerifier) {
		w.Decider().Prover().(DependencyAnalysisProverHandler).Assume2(term, label)
	})
}

func (p *DependencyAnalysisAwarePooledVerifiersT) AssumeAxiomsWithAnalysisInfo(axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string) {
	p.poolManager.foreachWorker(func(w WorkerVerifier) {
		w.Decider().Prover().AssumeAxiomsWithAnalysisInfo(axioms, description)
	})
}
