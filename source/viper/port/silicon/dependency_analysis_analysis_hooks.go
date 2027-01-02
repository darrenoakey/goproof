// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/AnalysisHooks.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// AnalysisHooks is the interface through which verification code reports to an analysis. Every method does nothing by default, which
// is the behaviour of a run without an analysis.
type AnalysisHooks interface {
	Is_AnalysisHooks()
	// BeginMember starts analyzing the given member.
	BeginMember(member silver.Member)
	EndMember()
	// EnterNode is called when symbolic execution reaches an AST node.
	//
	// @return the infos to use while processing the node. Additional dependency nodes requested by `info` are recorded
	//         as a side effect.
	EnterNode(analysisInfos AnalysisInfos, info silver.Info, node silver.Node) AnalysisInfos
	// @return the term, guarded by a label used for correctly tracking the term in the analysis
	WithLabel(term Term, sourceNodeId rt.Option[int]) Term
	// AddCustomDependencies is the hook to add custom dependencies (i.e. dependencies that would not be tracked otherwise) from all nodes in `sourceExps` to all nodes in `targetExps`.
	AddCustomDependencies(sourceExps []silver.Exp, targetExps []silver.Exp)
	RecordAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string])
}

// AnalysisHooksBase holds the default (do nothing) implementations of the trait AnalysisHooks.
type AnalysisHooksBase struct{ rt.SelfHolder }

func (b *AnalysisHooksBase) BeginMember(member silver.Member) {b.requireOrdinaryNoAnalysisHooks()}
func (b *AnalysisHooksBase) EndMember() {b.requireOrdinaryNoAnalysisHooks()}
func (b *AnalysisHooksBase) EnterNode(analysisInfos AnalysisInfos, info silver.Info, node silver.Node) AnalysisInfos { b.requireOrdinaryNoAnalysisHooks();
	return analysisInfos
}
func (b *AnalysisHooksBase) WithLabel(term Term, sourceNodeId rt.Option[int]) Term { b.requireOrdinaryNoAnalysisHooks();
	return term
}
func (b *AnalysisHooksBase) AddCustomDependencies(sourceExps []silver.Exp, targetExps []silver.Exp) {b.requireOrdinaryNoAnalysisHooks()}
func (b *AnalysisHooksBase) RecordAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string]) { b.requireOrdinaryNoAnalysisHooks();
}

// NoAnalysisHooksT is the object NoAnalysisHooks, which extends AnalysisHooks without overriding anything.
type NoAnalysisHooksT struct {
	AnalysisHooksBase
 sourceNoAnalysis *sourceNoAnalysisHooksOwner
 sourceNativeNoAnalysis bool
	_ byte
}

var NoAnalysisHooks = newNoAnalysisHooksT()

func newNoAnalysisHooksT() *NoAnalysisHooksT {
	x := &NoAnalysisHooksT{}
	x.InitSelf(x)
	return x
}

func (*NoAnalysisHooksT) Is_AnalysisHooks()      {}
