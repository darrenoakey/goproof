// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/verifier/DependencyAnalysisAwareVerifier.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisAwareVerifier is trait DependencyAnalysisAwareVerifier extends BaseVerifier with DependencyAnalysisAwareDeciderProvider.
type DependencyAnalysisAwareVerifier interface {
	BaseVerifier
	DependencyAnalysisAwareDeciderProvider
	Is_DependencyAnalysisAwareVerifier()

	/** The axiom nodes of all verifiers of this verification run. */
	AxiomNodeRegistry() *AxiomNodeRegistry

	AddPreconditionNodes(pres []silver.Exp)
	AddDependenciesForAbstractMember(pres []silver.Exp, posts []silver.Exp)
	AttachIntraproceduralResult(result VerificationResult, member silver.Member)
}

// DependencyAnalysisAwareVerifierBase holds the state and the concrete members of the traits DependencyAnalysisAwareVerifier
// and DependencyAnalysisAwareDeciderProvider. It is mixed into classes whose main chain already holds rt.SelfHolder, hence
// the decider provider, which has a SelfHolder of its own, is a named field. The classes embed this struct next to the base
// of their superclass, such that its members win over those of BaseVerifierBase, which is nested deeper.
type DependencyAnalysisAwareVerifierBase struct {
	thisDependencyAnalysisAwareVerifier DependencyAnalysisAwareVerifier
	dependencyAnalysisDeciderProvider   DependencyAnalysisAwareDeciderProviderBase
	dependencyAnalysisChunkFactory      ChunkFactory
}

// InitDependencyAnalysisAwareVerifier initialises the trait base. The constructor of BaseVerifier calls Decider, hence
// this function has to be called before the constructor body of the superclass.
func (b *DependencyAnalysisAwareVerifierBase) InitDependencyAnalysisAwareVerifier(self DependencyAnalysisAwareVerifier) {
	b.thisDependencyAnalysisAwareVerifier = self
	b.dependencyAnalysisDeciderProvider.InitDependencyAnalysisAwareDeciderProvider(self)
	b.dependencyAnalysisChunkFactory = NewDependencyAnalysisAwareChunkFactory(b.dependencyAnalysisAwareDecider())
}

func (*DependencyAnalysisAwareVerifierBase) Is_DependencyAnalysisAwareVerifier()        {}
func (*DependencyAnalysisAwareVerifierBase) Is_DependencyAnalysisAwareDeciderProvider() {}

// Decider overrides the member of BaseVerifier. The result is always a DependencyAnalysisAwareDecider.
func (b *DependencyAnalysisAwareVerifierBase) Decider() Decider {
	return b.dependencyAnalysisDeciderProvider.Decider()
}

// dependencyAnalysisAwareDecider is `decider` with the narrower type it has in Scala.
func (b *DependencyAnalysisAwareVerifierBase) dependencyAnalysisAwareDecider() DependencyAnalysisAwareDecider {
	return b.thisDependencyAnalysisAwareVerifier.Decider().(DependencyAnalysisAwareDecider)
}

func (b *DependencyAnalysisAwareVerifierBase) ChunkFactory() ChunkFactory {
	return b.dependencyAnalysisChunkFactory
}

/** Adds an assertion node for each conjunct of the preconditions, to which the callers of the member are joined. */
func (b *DependencyAnalysisAwareVerifierBase) AddPreconditionNodes(pres []silver.Exp) {
	decider := b.dependencyAnalysisAwareDecider()
	nodes := rt.FlatMap(rt.FlatMap(pres, silver.Exp.TopLevelConjuncts), func(pc silver.Exp) []GeneralAssertionNode {
		analysisInfos := decider.DefaultAnalysisInfos().AddInfo(pc.Info(), pc).
			WithJoinInfo(silver.NewSimpleDependencyAnalysisJoin(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(pc), silver.JoinType.Sink(), silver.EdgeType.Up(), false))
		return decider.GetDependencyAnalyzer().CreateAssertOrCheckNode(TrueObj, analysisInfos, false).ToSeq()
	})
	rt.Foreach(nodes, decider.GetDependencyAnalyzer().AddAssertionNode)
}

/** Records that the postconditions of a member without a body depend on its preconditions. */
func (b *DependencyAnalysisAwareVerifierBase) AddDependenciesForAbstractMember(pres []silver.Exp, posts []silver.Exp) {
	decider := b.dependencyAnalysisAwareDecider()
	decider.GetDependencyAnalyzer().AddDependenciesForAbstractMembers(rt.FlatMap(pres, silver.Exp.TopLevelConjuncts),
		rt.FlatMap(posts, silver.Exp.TopLevelConjuncts), decider.DefaultAnalysisInfos())
}

/** Builds the final graph of the current member and stores it in the given verification result. */
func (b *DependencyAnalysisAwareVerifierBase) AttachIntraproceduralResult(result VerificationResult, member silver.Member) {
	allErrors := rt.CollectType[*Failure](rt.Prepend(result, result.Previous()))
	result.SetIntraproceduralGraphResult(b.dependencyAnalysisAwareDecider().GetDependencyAnalyzer().BuildFinalGraph().Map(
		func(graph *DependencyGraph[*IntraProcedural]) *IntraproceduralGraphResult {
			return NewIntraproceduralGraphResult(graph, allErrors, member)
		}))
}

// DependencyAnalysisAwareMainVerifier is class DependencyAnalysisAwareMainVerifier(config, reporter, rootSymbExLogger)
// extends DefaultMainVerifier(config, reporter, rootSymbExLogger) with DependencyAnalysisAwareVerifier
// with DependencyAnalysisAwareFunctionVerificationUnitProvider.
type DependencyAnalysisAwareMainVerifier struct {
	DefaultMainVerifierBase
	DependencyAnalysisAwareVerifierBase

	axiomNodeRegistry                       rt.Lazy[*AxiomNodeRegistry]
	dependencyAnalysisAwarePoolManager      rt.Lazy[*DependencyAnalysisAwareVerificationPoolManager]
	dependencyAnalysisAwareAllProvers       rt.Lazy[*DependencyAnalysisAwareAllProversT]
	dependencyAnalysisAwareFunctionProvider rt.Lazy[*DependencyAnalysisAwareFunctionVerificationUnitProviderBase]
}

func NewDependencyAnalysisAwareMainVerifier(config *Config, reporter silver.Reporter, rootSymbExLogger SymbExLogger[MemberSymbExLogger]) *DependencyAnalysisAwareMainVerifier {
	x := &DependencyAnalysisAwareMainVerifier{}
	x.InitSelf(x)
	x.InitDependencyAnalysisAwareVerifier(x)
	x.InitDefaultMainVerifier(config, reporter, rootSymbExLogger)
	return x
}

func (*DependencyAnalysisAwareMainVerifier) Is_DependencyAnalysisAwareFunctionVerificationUnitProvider() {
}

// FunctionsSupporter is the member of the mixin DependencyAnalysisAwareFunctionVerificationUnitProvider. The nested object
// it returns is initialised on first use, since its constructor needs an initialised BaseVerifier.
func (x *DependencyAnalysisAwareMainVerifier) FunctionsSupporter() FunctionsSupporter {
	return x.dependencyAnalysisAwareFunctionProvider.Get(func() *DependencyAnalysisAwareFunctionVerificationUnitProviderBase {
		provider := &DependencyAnalysisAwareFunctionVerificationUnitProviderBase{}
		provider.InitDependencyAnalysisAwareFunctionVerificationUnitProvider(x)
		return provider
	}).FunctionsSupporter()
}

func (x *DependencyAnalysisAwareMainVerifier) AxiomNodeRegistry() *AxiomNodeRegistry {
	return x.axiomNodeRegistry.Get(func() *AxiomNodeRegistry {
		return NewAxiomNodeRegistry(x.Config().DependencyAnalysisOptions())
	})
}

// VerificationPoolManager_ is the protected lazy val _verificationPoolManager.
// The result is always a *DependencyAnalysisAwareVerificationPoolManager.
func (x *DependencyAnalysisAwareMainVerifier) VerificationPoolManager_() VerificationPoolManager {
	return x.dependencyAnalysisAwarePoolManager.Get(func() *DependencyAnalysisAwareVerificationPoolManager {
		return NewDependencyAnalysisAwareVerificationPoolManager(x)
	})
}

func (x *DependencyAnalysisAwareMainVerifier) VerificationPoolManager() VerificationPoolManager {
	return x.VerificationPoolManager_()
}

// CreateWorkerVerifier returns a *DependencyAnalysisAwareWorkerVerifier.
func (x *DependencyAnalysisAwareMainVerifier) CreateWorkerVerifier() WorkerVerifier {
	return NewDependencyAnalysisAwareWorkerVerifier(x, x.NextUniqueVerifierId(), x.Reporter(), x.DebugMode())
}

// AllProvers returns the object DependencyAnalysisAwareAllProvers, which is also a DependencyAnalysisProverHandler.
func (x *DependencyAnalysisAwareMainVerifier) AllProvers() AllProvers {
	return x.dependencyAnalysisAwareAllProvers.Get(func() *DependencyAnalysisAwareAllProversT {
		p := &DependencyAnalysisAwareAllProversT{dependencyAnalysisAwareMainVerifier: x}
		p.InitSelf(p)
		p.InitAllProvers(x)
		return p
	})
}

// DependencyAnalysisAwareAllProversT is the private object DependencyAnalysisAwareAllProvers extends AllProvers
// with DependencyAnalysisProverHandler; there is one instance per main verifier.
type DependencyAnalysisAwareAllProversT struct {
	AllProversBase
	dependencyAnalysisAwareMainVerifier *DependencyAnalysisAwareMainVerifier // the enclosing instance
}

func (*DependencyAnalysisAwareAllProversT) Is_DependencyAnalysisProverHandler() {}

func (p *DependencyAnalysisAwareAllProversT) AxiomNodeRegistry() *AxiomNodeRegistry {
	return p.dependencyAnalysisAwareMainVerifier.AxiomNodeRegistry()
}

func (p *DependencyAnalysisAwareAllProversT) Assume2(term Term, label rt.Option[string]) {
	p.dependencyAnalysisAwareMainVerifier.Decider().Prover().(DependencyAnalysisProverHandler).Assume2(term, label)
	p.dependencyAnalysisAwareMainVerifier.VerificationPoolManager_().PooledVerifiers().(DependencyAnalysisProverHandler).Assume2(term, label)
}

// AssumeAxiomsWithAnalysisInfo is the member of the mixin DependencyAnalysisProverHandler.
func (p *DependencyAnalysisAwareAllProversT) AssumeAxiomsWithAnalysisInfo(axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string) {
	DependencyAnalysisProverHandler_AssumeAxiomsWithAnalysisInfo(p, axioms, description)
}

func (x *DependencyAnalysisAwareMainVerifier) VerifyMember(v Verifier, member silver.Member, doVerify func(Verifier, silver.Member) []VerificationResult) []VerificationResult {
	v.Decider().AnalysisHooks().BeginMember(member)
	result := x.DefaultMainVerifierBase.VerifyMember(v, member, doVerify)
	v.Decider().AnalysisHooks().EndMember()
	return result
}

func (x *DependencyAnalysisAwareMainVerifier) AfterVerification(verificationResults []VerificationResult, program *silver.Program, inputFile rt.Option[string]) {
	config := x.Config()
	dependencyAnalysisResult := config.DependencyAnalysis().ToOption().Map(func(commands string) *DependencyAnalysisResult {
		return DependencyAnalysisTool.RunDependencyAnalysisWorkflow(commands, config.DependencyAnalysisOptions(), verificationResults,
			x.AxiomNodeRegistry().Current().Nodes(), program, inputFile)
	})
	if analysisReporter, ok := x.Reporter().(*DependencyAnalysisReporter); ok {
		if res, ok := dependencyAnalysisResult.Unpack(); ok {
			analysisReporter.SetFinalGraphQueries(rt.Some(res.FinalGraphQueries()))
		}
	}
}

// DependencyAnalysisAwareWorkerVerifier is class DependencyAnalysisAwareWorkerVerifier(mainVerifier, uniqueId, reporter, debugMode)
// extends WorkerVerifier(mainVerifier, uniqueId, reporter, debugMode) with DependencyAnalysisAwareVerifier
// with DependencyAnalysisAwareMethodVerificationUnitProvider.
type DependencyAnalysisAwareWorkerVerifier struct {
	WorkerVerifierBase
	DependencyAnalysisAwareVerifierBase

	dependencyAnalysisAwareMainVerifier   *DependencyAnalysisAwareMainVerifier
	dependencyAnalysisAwareMethodProvider rt.Lazy[*DependencyAnalysisAwareMethodVerificationUnitProviderBase]
}

func NewDependencyAnalysisAwareWorkerVerifier(mainVerifier *DependencyAnalysisAwareMainVerifier, uniqueId string, reporter silver.Reporter, debugMode bool) *DependencyAnalysisAwareWorkerVerifier {
	x := &DependencyAnalysisAwareWorkerVerifier{dependencyAnalysisAwareMainVerifier: mainVerifier}
	x.InitSelf(x)
	x.InitDependencyAnalysisAwareVerifier(x)
	x.InitWorkerVerifier(mainVerifier, uniqueId, reporter, debugMode)
	return x
}

func (*DependencyAnalysisAwareWorkerVerifier) Is_DependencyAnalysisAwareMethodVerificationUnitProvider() {
}

// MethodSupporter is the member of the mixin DependencyAnalysisAwareMethodVerificationUnitProvider. The nested object it
// returns is initialised on first use.
func (x *DependencyAnalysisAwareWorkerVerifier) MethodSupporter() MethodSupporter {
	return x.dependencyAnalysisAwareMethodProvider.Get(func() *DependencyAnalysisAwareMethodVerificationUnitProviderBase {
		provider := &DependencyAnalysisAwareMethodVerificationUnitProviderBase{}
		provider.InitDependencyAnalysisAwareMethodVerificationUnitProvider(x)
		return provider
	}).MethodSupporter()
}

func (x *DependencyAnalysisAwareWorkerVerifier) AxiomNodeRegistry() *AxiomNodeRegistry {
	return x.dependencyAnalysisAwareMainVerifier.AxiomNodeRegistry()
}
