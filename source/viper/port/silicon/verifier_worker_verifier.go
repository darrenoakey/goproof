// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/verifier/WorkerVerifier.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// WorkerVerifier is class WorkerVerifier(mainVerifier, uniqueId, reporter, debugMode) extends BaseVerifier(Verifier.config, uniqueId)
// with DefaultMethodVerificationUnitProvider with DefaultCfgVerificationUnitProvider.
type WorkerVerifier interface {
	BaseVerifier
	DefaultMethodVerificationUnitProvider
	DefaultCfgVerificationUnitProvider
	Is_WorkerVerifier()
}

// WorkerVerifierBase holds the state and behaviour of class WorkerVerifier.
type WorkerVerifierBase struct {
 sourceWorker *sourceWorkerVerifierOwner
	BaseVerifierBase

	mainVerifier MainVerifier
	reporter     silver.Reporter
	debugMode    bool

	// Nested Scala objects, which are initialised on first use
	defaultMethodSupporter rt.Lazy[*DefaultMethodSupporterT]
	cfgSupporter           rt.Lazy[*CfgSupporterT]

	statefulSubcomponents []silver.StatefulComponent
}

// WorkerVerifierImpl is the instantiable class WorkerVerifier.
type WorkerVerifierImpl struct {
	WorkerVerifierBase
}

func NewWorkerVerifier(mainVerifier MainVerifier, uniqueId string, reporter silver.Reporter, debugMode bool) WorkerVerifier {
	x := &WorkerVerifierImpl{}
	x.InitSelf(x)
	x.InitWorkerVerifier(mainVerifier, uniqueId, reporter, debugMode)
	return x
}

// InitWorkerVerifier is the constructor body. As in Scala, it calls the overridable member methodSupporter;
// a subclass overriding that member has to be able to answer it before calling this function.
func (b *WorkerVerifierBase) InitWorkerVerifier(mainVerifier MainVerifier, uniqueId string, reporter silver.Reporter, debugMode bool) {
 b.requireOrdinarySourceWorker()
	b.mainVerifier = mainVerifier
	b.reporter = reporter
	b.debugMode = debugMode
	b.InitBaseVerifier(VerifierObj.Config(), uniqueId)

	self := b.Self().(WorkerVerifier)
	b.statefulSubcomponents = []silver.StatefulComponent{
		self.MethodSupporter(),
		self.CfgSupporter(),
	}
}

func (*WorkerVerifierBase) Is_WorkerVerifier()                        {}
func (*WorkerVerifierBase) Is_DefaultMethodVerificationUnitProvider() {}
func (*WorkerVerifierBase) Is_DefaultCfgVerificationUnitProvider()    {}

func (b *WorkerVerifierBase) Reporter() silver.Reporter { b.requireSourceWorkerPrimaryIfMarked();return b.reporter }

func (b *WorkerVerifierBase) DebugMode() bool { b.requireSourceWorkerPrimaryIfMarked();return b.debugMode }

// DefaultMethodSupporter is the object DefaultMethodVerificationUnitProvider.DefaultMethodSupporter.
func (b *WorkerVerifierBase) DefaultMethodSupporter() *DefaultMethodSupporterT {
 if b.sourceWorker!=nil{x,k:=sourceWorkerVerifierMethod(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier method module held"})};return x}
	return b.defaultMethodSupporter.Get(func() *DefaultMethodSupporterT { return NewDefaultMethodSupporterT(b.Self().(Verifier)) })
}

// MethodSupporter is the member of DefaultMethodVerificationUnitProvider.
func (b *WorkerVerifierBase) MethodSupporter() MethodSupporter {
	return b.Self().(WorkerVerifier).DefaultMethodSupporter()
}

// CfgSupporter is the object DefaultCfgVerificationUnitProvider.cfgSupporter.
func (b *WorkerVerifierBase) CfgSupporter() *CfgSupporterT {
 if b.sourceWorker!=nil{x,k:=sourceWorkerVerifierCfg(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier CFG module held"})};return x}
	return b.cfgSupporter.Get(func() *CfgSupporterT { return NewCfgSupporterT(b.Self().(Verifier)) })
}

func (b *WorkerVerifierBase) VerificationPoolManager() VerificationPoolManager {
 if b.sourceWorker!=nil&&!sourceWorkerVerifierKnown(b){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier pool getter held"})}
	return b.mainVerifier.VerificationPoolManager()
}

func (b *WorkerVerifierBase) OpenSymbExLogger(member silver.Member) {
 b.requireOrdinarySourceWorker()
	b.SetSymbExLog(b.mainVerifier.RootSymbExLogger().OpenMemberScope(member, b.Self().(WorkerVerifier).Decider().Pcs()))
}

/* Lifetime */

func (b *WorkerVerifierBase) Start() {
 if b.sourceWorker!=nil{if !sourceWorkerVerifierLifecycle(b,"Start"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier lifecycle held"})};return}
	b.BaseVerifierBase.Start()
	for _, c := range b.statefulSubcomponents {
		c.Start()
	}
}

func (b *WorkerVerifierBase) Reset() {
 b.requireOrdinarySourceWorker()
	b.BaseVerifierBase.Reset()
	for _, c := range b.statefulSubcomponents {
		c.Reset()
	}
}

func (b *WorkerVerifierBase) Stop() {
 if b.sourceWorker!=nil{if !sourceWorkerVerifierLifecycle(b,"Stop"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier lifecycle held"})};return}
	b.BaseVerifierBase.Stop()
	for _, c := range b.statefulSubcomponents {
		c.Stop()
	}
}
