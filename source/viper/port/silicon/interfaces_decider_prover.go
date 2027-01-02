// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/interfaces/decider/Prover.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type Result interface {
	Is_Result()
}

type SatT struct{ _ byte }

var Sat = &SatT{}

func (*SatT) Is_Result() {}

type UnsatT struct{ _ byte }

var Unsat = &UnsatT{}

func (*UnsatT) Is_Result() {}

type UnknownT struct{ _ byte }

var Unknown = &UnknownT{}

func (*UnknownT) Is_Result() {}

// TODO: Should be generic, not hardcoded to Strings
type ProverLike interface {
	Is_ProverLike()
	DebugMode() bool
	PreambleAssumptions() []*DebugAxiom
	SetPreambleAssumptions(v []*DebugAxiom)
	Emit(content string)
	Emit2(contents []string)
	EmitSettings(contents []string)
	AssumeAxioms(terms *InsertionOrderedSet[Term], description string)
	AssumeAxiomsWithAnalysisInfo(axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string)
	SetOption(name string, value string) string
	Assume(term Term)
	Declare(decl Decl)
	// By-name, such that callers' (potentially expensive) comment strings are only built if they are needed
	Comment(content func() string)
	Saturate(timeout int, comment string)
	Saturate2(data rt.Option[*ProverStateSaturationTimeout])
}

// ProverLikeBase holds the state and concrete members of the trait ProverLike.
type ProverLikeBase struct {
	rt.SelfHolder
	debugMode           bool
	preambleAssumptions []*DebugAxiom
}

// ProverLikeInit computes the eager val debugMode and initialises preambleAssumptions.
func (b *ProverLikeBase) ProverLikeInit() { sourceStdIOProverLikeNativeGuard(b);
	b.debugMode = VerifierObj.Config().EnableDebugging().Apply()
	b.preambleAssumptions = []*DebugAxiom{}
}

func (b *ProverLikeBase) DebugMode() bool { if o:=sourceAggregateMarker(b);o!=nil{if !sourceAggregateBaseKnown(o,b){sourceAggregateUnavailable()};return o.debug};sourceStdIOProverLikeNativeGuard(b);return b.debugMode }

func (b *ProverLikeBase) PreambleAssumptions() []*DebugAxiom { sourceStdIOProverLikeNativeGuard(b); return b.preambleAssumptions }

func (b *ProverLikeBase) SetPreambleAssumptions(v []*DebugAxiom) { sourceStdIOProverLikeNativeGuard(b); b.preambleAssumptions = v }

func (b *ProverLikeBase) Emit2(contents []string) { sourceStdIOProverLikeNativeGuard(b);
	self := b.Self().(ProverLike)
	for _, c := range contents {
		self.Emit(c)
	}
}

func (b *ProverLikeBase) AssumeAxioms(terms *InsertionOrderedSet[Term], description string) { sourceStdIOProverLikeNativeGuard(b);
	self := b.Self().(ProverLike)
	if self.DebugMode() {
		self.SetPreambleAssumptions(rt.Append(self.PreambleAssumptions(), NewDebugAxiom(description, terms)))
	}
	for _, t := range terms.Iterator() {
		self.Assume(t)
	}
}

// Assumes the given axioms and, if the prover supports an analysis, records them together with their infos.
func (b *ProverLikeBase) AssumeAxiomsWithAnalysisInfo(axioms *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]], description string) { sourceStdIOProverLikeNativeGuard(b);
	self := b.Self().(ProverLike)
	ts := []Term{}
	for _, ax := range axioms.Iterator() {
		ts = append(ts, ax.F1)
	}
	self.AssumeAxioms(InsertionOrderedSetObj_Apply4[Term](ts), description)
}

type Prover interface {
	ProverLike
	silver.StatefulComponent
	Is_Prover()
	Start2(userArgsString rt.Option[string])
	Assert(goal Term, timeout rt.Option[int]) bool
	Check(timeout rt.Option[int]) Result
	Fresh(id string, argSorts []Sort, resultSort Sort) Function
	Statistics() rt.Map[string, string]
	HasModel() bool
	IsModelValid() bool
	GetModel() *silver.Model
	GetReasonUnknown() *string // nil is null
	ClearLastAssert()
	Name() string
	MinVersion() *Version
	MaxVersion() rt.Option[*Version]
	Version() *Version
	StaticPreamble() string
	RandomizeSeedsOptions() []string
	PushPopScopeDepth() int
	Push(n int, timeout rt.Option[int])
	Pop(n int)
	GetAllDecls() []Decl
	GetAllEmits() []string
}

func (*ProverLikeBase) Is_ProverLike() {}
