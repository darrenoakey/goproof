// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/decider/DependencyAnalysisAwareDeciderProvider.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisHandler is the trait viper.silicon.decider.DependencyAnalysisHandler.
type DependencyAnalysisHandler interface {
	Is_DependencyAnalysisHandler()
	GetDependencyAnalyzer() DependencyAnalyzer
	RegisterChunk(buildChunk func(Term) GeneralChunk, perm Term, analysisInfos *AnalysisInfosForChunks) GeneralChunk
	CreateAnalysisLabelNode(sourceNodeId rt.Option[int]) rt.Option[*LabelNode]
}

// DependencyAnalysisAwareDeciderProvider is the trait of the same name.
type DependencyAnalysisAwareDeciderProvider interface {
	DefaultDeciderProvider
	Is_DependencyAnalysisAwareDeciderProvider()
}

// DependencyAnalysisAwareDeciderProviderBase holds the concrete members of DependencyAnalysisAwareDeciderProvider.
type DependencyAnalysisAwareDeciderProviderBase struct {
	rt.SelfHolder
	self_          DependencyAnalysisAwareDeciderProvider
	daDecider      DependencyAnalysisAwareDecider
	daDeciderReady bool
}

func (b *DependencyAnalysisAwareDeciderProviderBase) InitDependencyAnalysisAwareDeciderProvider(self DependencyAnalysisAwareDeciderProvider) {
	b.InitSelf(self)
	b.self_ = self
}

func (*DependencyAnalysisAwareDeciderProviderBase) Is_DependencyAnalysisAwareDeciderProvider() {}

// Decider is `override def decider: DependencyAnalysisAwareDecider = DADecider`.
// It shadows DefaultDeciderProviderBase.Decider; the result is always a DependencyAnalysisAwareDecider.
func (b *DependencyAnalysisAwareDeciderProviderBase) Decider() Decider {
	if !b.daDeciderReady {
		b.daDecider = NewDADeciderT(b.self_.(DependencyAnalysisAwareVerifier))
		b.daDeciderReady = true
	}
	return b.daDecider
}

// DADeciderT is the per-instance object DependencyAnalysisAwareDeciderProvider.DADecider of Scala.
type DADeciderT struct {
	AbstractDeciderBase
	provider           DependencyAnalysisAwareVerifier // the self-type `v: DependencyAnalysisAwareVerifier =>`
	dependencyAnalyzer DependencyAnalyzer
	hooks              *DependencyAnalysisHooksT
}

func NewDADeciderT(provider DependencyAnalysisAwareVerifier) *DADeciderT {
	x := &DADeciderT{provider: provider}
	x.InitAbstractDecider(x, provider)
	x.dependencyAnalyzer = NewNoDependencyAnalyzer()
	x.hooks = newDependencyAnalysisHooksT(x)
	return x
}

func (*DADeciderT) Is_AbstractDecider()                {}
func (*DADeciderT) Is_DependencyAnalysisHandler()      {}
func (*DADeciderT) Is_DependencyAnalysisAwareDecider() {}

func (d *DADeciderT) IsDependencyAnalysisEnabledForMember() bool {
	_, isNoop := d.dependencyAnalyzer.(*NoDependencyAnalyzer)
	return !isNoop
}

func (d *DADeciderT) DefaultAnalysisInfos() AnalysisInfos {
	return AnalysisInfosObj.Default(d.IsDependencyAnalysisEnabledForMember())
}

func (d *DADeciderT) GetProver(prover string) Prover {
	if prover == Z3ProverStdIOObj.Name() {
		return NewDependencyAnalysisAwareZ3ProverStdIO(
			d.provider.UniqueId(), d.provider.TermConverter(), d.provider.IdentifierFactory(), d.provider.Reporter(),
			d.provider.AxiomNodeRegistry())
	}
	msg1 := "Prover '" + prover + "' not supported in combination with the dependency analysis. Defaulting to " + Z3ProverStdIOObj.Name() + "."
	d.provider.Logger().Warn(msg1)
	return d.GetProver(Z3ProverStdIOObj.Name())
}

// daProver is `prover` with the type `P = DependencyAnalysisAwareZ3ProverStdIO` it has in this decider.
func (d *DADeciderT) daProver() *DependencyAnalysisAwareZ3ProverStdIO {
	return d.prover_.(*DependencyAnalysisAwareZ3ProverStdIO)
}

func (d *DADeciderT) GetDependencyAnalyzer() DependencyAnalyzer { return d.dependencyAnalyzer }

func (d *DADeciderT) AnalysisHooks() AnalysisHooks { return d.hooks }

func (d *DADeciderT) AssumeWithoutSmokeChecks(terms *InsertionOrderedSet[Term], analysisInfos AnalysisInfos, isDefinition bool) {
	/* The assumptions are registered first since the resulting node ids are needed to label the terms in the prover. */
	nodeIds := d.registerAssumptions(terms, analysisInfos)
	d.AssumeWithoutSmokeChecksInternal(terms, isDefinition, func(t Term) rt.Option[int] { return nodeIds.Apply(t) },
		func(t Term) {
			d.daProver().Assume2(t, DependencyAnalyzerObj.CreateAssumptionLabel(nodeIds.Apply(t)))
		})
}

func (d *DADeciderT) AssumeLabel(term Term, nodeId rt.Option[int]) {
	d.pathConditions.AddAnalysisLabel(term, nodeId)
	d.daProver().Assume2(term, DependencyAnalyzerObj.CreateAssumptionLabel(nodeId))
}

func (d *DADeciderT) registerAssumptions(terms *InsertionOrderedSet[Term], analysisInfos AnalysisInfos) rt.Map[Term, rt.Option[int]] {
	out := rt.EmptyMap[Term, rt.Option[int]]()
	for _, t := range terms.Iterator() {
		out = out.Updated(t, d.dependencyAnalyzer.AddAssumption(t, analysisInfos, rt.None[string]()))
	}
	return out
}

/* Unlike the default decider, terms that are already path conditions are not considered known: every occurrence of
 * an assumption needs its own dependency node, and dropping a repeated term would lose the dependencies on it. */
func (d *DADeciderT) IsKnownToBeTrue(t Term) bool {
	return rt.Equal(t, TrueObj)
}

func (d *DADeciderT) DeciderAssertInternal(t Term, timeout rt.Option[int], analysisInfos AnalysisInfos, isCheck bool) rt.Tuple2[bool, rt.Option[int]] {
	assertNode := d.dependencyAnalyzer.CreateAssertOrCheckNode(t, analysisInfos, isCheck)
	label := DependencyAnalyzerObj.CreateAssertionLabel(assertNode.Map(func(n GeneralAssertionNode) int { return n.Id() }))

	result := d.ProverAssert(t, timeout, func() bool {
		return d.daProver().Assert2(t, timeout, label)
	})

	if d.IsPathMarkedInfeasible() {
		d.dependencyAnalyzer.AddDependency(d.pathConditions.InfeasibilityNodeId(), assertNode.Map(func(n GeneralAssertionNode) int { return n.Id() }))
	} else if result {
		assertNode.Foreach(func(node GeneralAssertionNode) {
			d.dependencyAnalyzer.ProcessUnsatCoreAndAddDependencies(d.daProver().GetLastUnsatCore(), node.Id())
		})
	}

	if result {
		assertNode.Foreach(func(node GeneralAssertionNode) {
			d.dependencyAnalyzer.AddAssertionNode(node)
		})
	}

	if result {
		return rt.T2(result, assertNode.Map(func(n GeneralAssertionNode) int { return n.Id() }))
	}
	return rt.T2(result, rt.None[int]())
}

func (d *DADeciderT) FailedAssertionInfos(analysisInfos AnalysisInfos) AnalysisInfos {
	return analysisInfos.OverrideDependencyType2(silver.Explicit)
}

func (d *DADeciderT) CheckSmoke(analysisInfos AnalysisInfos, isAssert bool) bool {
	checkNode := d.dependencyAnalyzer.CreateAssertOrCheckNode(FalseObj, analysisInfos, !isAssert)

	if d.IsPathMarkedInfeasible() {
		checkNode.Foreach(func(node GeneralAssertionNode) { d.dependencyAnalyzer.AddAssertionNode(node) })
		d.dependencyAnalyzer.AddDependency(d.pathConditions.InfeasibilityNodeId(), checkNode.Map(func(n GeneralAssertionNode) int { return n.Id() }))
		return true
	}
	result := d.CheckSmokeInternal(isAssert)

	if result {
		checkNode.Foreach(func(node GeneralAssertionNode) { d.dependencyAnalyzer.AddAssertionNode(node) })
		checkNode.Foreach(func(node GeneralAssertionNode) {
			d.dependencyAnalyzer.ProcessUnsatCoreAndAddDependencies(d.daProver().GetLastUnsatCore(), node.Id())
		})
		infeasibleNodeId := d.dependencyAnalyzer.AddInfeasibilityNode(!isAssert, analysisInfos)
		d.dependencyAnalyzer.AddDependency(checkNode.Map(func(n GeneralAssertionNode) int { return n.Id() }), infeasibleNodeId)
		d.pathConditions.SetCurrentInfeasibilityNode(infeasibleNodeId)
	} else if isAssert {
		checkNode.Foreach(func(node GeneralAssertionNode) { d.dependencyAnalyzer.AddAssertionNode(node.GetAssertFailedNode()) })
	}
	return result
}

func (d *DADeciderT) HandleFailedAssertion(failedAssertion Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos, assumeFailedAssertion bool) {
	d.dependencyAnalyzer.AddAssertionFailedNode(failedAssertion, analysisInfos)
	d.AbstractDeciderBase.HandleFailedAssertion(failedAssertion, e, finalExp, analysisInfos, assumeFailedAssertion)
}

func (d *DADeciderT) HandleInfeasiblePath(hasAssertions bool, hasAssumptions bool, analysisInfos AnalysisInfos) {
	if !d.IsPathMarkedInfeasible() {
		return
	}
	d.AbstractDeciderBase.HandleInfeasiblePath(hasAssertions, hasAssumptions, analysisInfos)
	if hasAssertions {
		d.dependencyAnalyzer.AddAssertionWithDepToInfeasNode(d.pathConditions.InfeasibilityNodeId(), analysisInfos)
	}
	if hasAssumptions {
		d.dependencyAnalyzer.AddAssumption(TrueObj, analysisInfos, rt.None[string]())
	}
}

func (d *DADeciderT) RegisterChunk(buildChunk func(Term) GeneralChunk, perm Term, analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	if !d.IsDependencyAnalysisEnabledForMember() {
		return buildChunk(perm)
	}

	labelNodeOpt := d.CreateAnalysisLabelNode(rt.None[int]())

	if analysisInfos.IsExhaledChunk() {
		return d.dependencyAnalyzer.RegisterExhaleChunk(buildChunk, perm, labelNodeOpt, analysisInfos.AnalysisInfos())
	}
	return d.dependencyAnalyzer.RegisterInhaleChunk(buildChunk, perm, labelNodeOpt, analysisInfos.AnalysisInfos())
}

func (d *DADeciderT) CreateAnalysisLabelNode(sourceNodeId rt.Option[int]) rt.Option[*LabelNode] {
	if !d.IsDependencyAnalysisEnabledForMember() {
		return rt.None[*LabelNode]()
	}

	label := d.Fresh4(silver.NewLocalVar(DependencyAnalyzerObj.AnalysisLabelName(), silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos)).F1
	labelNode := d.dependencyAnalyzer.CreateLabelNode(label, sourceNodeId)
	d.AssumeLabel(label, labelNode.Map(func(n *LabelNode) int { return n.Id() }))
	return labelNode
}

// DependencyAnalysisHooksT is the private object DependencyAnalysisHooks of Scala.
type DependencyAnalysisHooksT struct {
	AnalysisHooksBase
	owner *DADeciderT
}

func newDependencyAnalysisHooksT(owner *DADeciderT) *DependencyAnalysisHooksT {
	x := &DependencyAnalysisHooksT{owner: owner}
	x.InitSelf(x)
	return x
}

func (*DependencyAnalysisHooksT) Is_AnalysisHooks() {}

func (h *DependencyAnalysisHooksT) BeginMember(member silver.Member) {
	isAnalysisEnabled := DependencyAnalyzerObj.ExtractEnableAnalysisFromInfo(member.Info()).GetOrElse(func() bool { return true })
	if isAnalysisEnabled {
		h.owner.dependencyAnalyzer = NewDefaultDependencyAnalyzer(member, VerifierObj.Config().DependencyAnalysisOptions(), h.owner.provider.AxiomNodeRegistry().Current())
	} else {
		h.owner.dependencyAnalyzer = NewNoDependencyAnalyzer()
	}
}

func (h *DependencyAnalysisHooksT) EndMember() {
	h.owner.dependencyAnalyzer = NewNoDependencyAnalyzer()
}

/**
 * Adds the given info to the analysis infos and creates the additional assertion and assumption nodes it requests.
 * An additional assertion on an infeasible path depends on the path's infeasibility node.
 */
func (h *DependencyAnalysisHooksT) EnterNode(analysisInfos AnalysisInfos, info silver.Info, node silver.Node) AnalysisInfos {
	newAnalysisInfos := analysisInfos.AddInfo(info, node)
	for _, extra := range silver.Info_GetAllInfos[silver.AdditionalDependencyNodeInfo](info) {
		switch extra.(type) {
		case *silver.AdditionalAssertionNode:
			h.owner.dependencyAnalyzer.CreateAssertOrCheckNode(TrueObj, newAnalysisInfos, false).Foreach(func(n GeneralAssertionNode) {
				h.owner.dependencyAnalyzer.AddAssertionNode(n)
				if h.owner.IsPathMarkedInfeasible() {
					h.owner.dependencyAnalyzer.AddDependency(h.owner.pathConditions.InfeasibilityNodeId(), rt.Some(n.Id()))
				}
			})
		case *silver.AdditionalAssumptionNode:
			h.owner.dependencyAnalyzer.AddAssumption(TrueObj, newAnalysisInfos, rt.None[string]())
		default:
			panic(rt.NewMatchError(extra))
		}
	}
	return newAnalysisInfos
}

/**
 * Guards the term with a fresh label, which appears in the unsat core whenever the term is used in a proof. The
 * label's node depends on the given node, if any. Without an analysis of the current member, and for `True`, the
 * term is returned unchanged.
 */
func (h *DependencyAnalysisHooksT) WithLabel(term Term, sourceNodeId rt.Option[int]) Term {
	if !h.owner.IsDependencyAnalysisEnabledForMember() || rt.Equal(term, TrueObj) {
		return term
	}
	return h.owner.CreateAnalysisLabelNode(sourceNodeId).Map(func(n *LabelNode) Term {
		return ImpliesObj.Apply(rt.T2(n.Term(), term))
	}).GetOrElse(func() Term { return term })
}

func (h *DependencyAnalysisHooksT) AddCustomDependencies(sourceExps []silver.Exp, targetExps []silver.Exp) {
	h.owner.dependencyAnalyzer.AddCustomDependenciesBetweenMergeInfos(sourceExps, targetExps)
}

func (h *DependencyAnalysisHooksT) RecordAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string]) {
	h.owner.dependencyAnalyzer.AddAssumption(assumption, analysisInfos, description)
}

// DependencyAnalysisAwareDecider is the trait DependencyAnalysisAwareDeciderProvider.DependencyAnalysisAwareDecider.
type DependencyAnalysisAwareDecider interface {
	AbstractDecider
	DependencyAnalysisHandler
	Is_DependencyAnalysisAwareDecider()
	AssumeLabel(term Term, nodeId rt.Option[int])
}

// DependencyAnalysisAwareDeciderProvider_Decider is the overridden `def decider: DependencyAnalysisAwareDecider = DADecider`.
func DependencyAnalysisAwareDeciderProvider_Decider(self DependencyAnalysisAwareDeciderProvider) DependencyAnalysisAwareDecider {
	return self.Decider().(DependencyAnalysisAwareDecider)
}
