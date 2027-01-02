// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/decider/DependencyAnalysisAwareZ3ProverStdIO.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type DependencyAnalysisAwareZ3ProverStdIO struct {
	Z3ProverStdIOBase
	axiomNodeRegistry *AxiomNodeRegistry
	lastUnsatCore     []string
}

func NewDependencyAnalysisAwareZ3ProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter,
	identifierFactory IdentifierFactory, reporter silver.Reporter, axiomNodeRegistry *AxiomNodeRegistry) *DependencyAnalysisAwareZ3ProverStdIO {
	x := &DependencyAnalysisAwareZ3ProverStdIO{}
	x.InitSelf(x)
	x.InitZ3ProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
	x.axiomNodeRegistry = axiomNodeRegistry
	return x
}

func (*DependencyAnalysisAwareZ3ProverStdIO) Is_Z3ProverStdIO()                 {}
func (*DependencyAnalysisAwareZ3ProverStdIO) Is_DependencyAnalysisProverHandler() {}

func (b *DependencyAnalysisAwareZ3ProverStdIO) AxiomNodeRegistry() *AxiomNodeRegistry {
	return b.axiomNodeRegistry
}

/* The labels in the UNSAT core of the most recent assertion or check that was proven. */
func (b *DependencyAnalysisAwareZ3ProverStdIO) GetLastUnsatCore() []string {
	return b.lastUnsatCore
}

func (b *DependencyAnalysisAwareZ3ProverStdIO) Assume2(term Term, label rt.Option[string]) {
	b.AssumeInternal(b.TermConverter().Convert(term), label)
}

func (b *DependencyAnalysisAwareZ3ProverStdIO) Assert2(goal Term, timeout rt.Option[int], label rt.Option[string]) bool {
	return b.AssertInternal(b.TermConverter().Convert(goal), timeout, label)
}

func (b *DependencyAnalysisAwareZ3ProverStdIO) OnUnsat() {
	b.WriteLine("(get-unsat-core)")
	unsatCore := b.ReadLine()
	unsatCore = strings.ReplaceAll(unsatCore, "(", "")
	unsatCore = strings.ReplaceAll(unsatCore, ")", "")
	b.lastUnsatCore = proverStdIOSplitJava(unsatCore, " ")
}

// AssumeAxiomsWithAnalysisInfo overrides ProverLike.AssumeAxiomsWithAnalysisInfo with the
// concrete member of the trait DependencyAnalysisProverHandler (see below).
func (b *DependencyAnalysisAwareZ3ProverStdIO) AssumeAxiomsWithAnalysisInfo(axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string) {
	DependencyAnalysisProverHandler_AssumeAxiomsWithAnalysisInfo(b, axioms, description)
}

// DependencyAnalysisProverHandler is the trait viper.silicon.decider.DependencyAnalysisProverHandler.
type DependencyAnalysisProverHandler interface {
	ProverLike
	Is_DependencyAnalysisProverHandler()
	AxiomNodeRegistry() *AxiomNodeRegistry
	Assume2(term Term, label rt.Option[string])
}

// DependencyAnalysisProverHandler_AssumeAxiomsWithAnalysisInfo is the concrete member
// assumeAxiomsWithAnalysisInfo of the trait DependencyAnalysisProverHandler.
func DependencyAnalysisProverHandler_AssumeAxiomsWithAnalysisInfo(self DependencyAnalysisProverHandler, axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string) {
	if self.DebugMode() {
		ts := []Term{}
		for _, ax := range axioms.Iterator() {
			ts = append(ts, ax.F1)
		}
		self.SetPreambleAssumptions(rt.Append(self.PreambleAssumptions(), NewDebugAxiom(description, InsertionOrderedSetObj_Apply4[Term](ts))))
	}

	for _, axiom := range axioms.Iterator() {
		analysisAxiomInfo := axiom.F2
		if analysisAxiomInfo.AnalysisInfos().AnalysisEnabled() {
			id := self.AxiomNodeRegistry().AddAxiom(axiom.F1, analysisAxiomInfo, rt.None[string]())
			self.Assume2(axiom.F1, DependencyAnalyzerObj.CreateAxiomLabel(rt.Some(id)))
		} else {
			self.Assume(axiom.F1)
		}
	}
}
