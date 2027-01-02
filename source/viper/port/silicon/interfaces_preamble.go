// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/interfaces/Preamble.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type PreambleReader[I, O any] interface {
	Is_PreambleReader()
	ReadPreamble(resource I) []O
	ReadParametricPreamble(resource string, substitutions rt.Map[I, O]) []O
	EmitPreamble(preamble []O, sink ProverLike, isOptions bool)
	EmitPreamble2(resource I, sink ProverLike, isOptions bool)
	EmitParametricPreamble(resource string, substitutions rt.Map[I, O], sink ProverLike)
}

// PreambleReaderBase holds the concrete member of the trait PreambleReader.
type PreambleReaderBase[I, O any] struct {
	rt.SelfHolder
}

func (b *PreambleReaderBase[I, O]) EmitPreamble2(resource I, sink ProverLike, isOptions bool) {
	self := b.Self().(PreambleReader[I, O])
	self.EmitPreamble(self.ReadPreamble(resource), sink, isOptions)
}

type PreambleContributor[SO, SY, AX any] interface {
	silver.StatefulComponent
	Is_PreambleContributor()
	Analyze(program *silver.Program)
	SortsAfterAnalysis() []SO
	DeclareSortsAfterAnalysis(sink ProverLike)
	DeclareSymbolsAfterAnalysis(sink ProverLike)
	EmitAxiomsAfterAnalysis(sink ProverLike)
}

type VerifyingPreambleContributor[SO, SY, AX any, U silver.Node] interface {
	PreambleContributor[SO, SY, AX]
	VerificationUnit[U]
	Is_VerifyingPreambleContributor()
	SortsAfterVerification() []SO
	DeclareSortsAfterVerification(sink ProverLike)
	SymbolsAfterVerification() []SY
	DeclareSymbolsAfterVerification(sink ProverLike)
	AxiomsAfterVerification() []AX
	EmitAxiomsAfterVerification(sink ProverLike)
}
