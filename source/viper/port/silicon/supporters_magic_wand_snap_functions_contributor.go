// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/MagicWandSnapFunctionsContributor.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/**
 * Add function declarations when the proof makes use of MagicWandSnapFunctions (MWSF).
 * Those are used to preserve values across multiple applications of a magic wand, e.g. by using an applying expression.
 *
 * @param preambleReader Reader that returns the content of some given SMT2 files.
 */
// MagicWandSnapFunctionsContributor is class MagicWandSnapFunctionsContributor(preambleReader)
// extends PreambleContributor[Sort, String, String].
type MagicWandSnapFunctionsContributor struct {
	rt.SelfHolder
	preambleReader PreambleReader[string, string]
 sourceMagicWandPreamble *sourceMagicWandPreambleOwner
	/** Set for the sort [[viper.silicon.state.terms.sorts.MagicWandSnapFunction]] */
	collectedSorts *InsertionOrderedSet[Sort]
	/** Set for all function declaration related to [[viper.silicon.state.terms.sorts.MagicWandSnapFunction]] */
	collectedFunctionDecls []string
}

func NewMagicWandSnapFunctionsContributor(preambleReader PreambleReader[string, string]) *MagicWandSnapFunctionsContributor {
	x := &MagicWandSnapFunctionsContributor{preambleReader: preambleReader}
	x.InitSelf(x)
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []string{}
	return x
}

func (*MagicWandSnapFunctionsContributor) Is_PreambleContributor() {}

/** File which contains all function declarations in the SMT2 syntax. */
func (*MagicWandSnapFunctionsContributor) fILE_DECLARATIONS() string {
	return "/magic_wand_snap_functions_declarations.smt2"
}

/* Functionality */

/**
 * Add all function declarations when a program contains magic wands.
 *
 * @param program AST of the program to prove.
 */
func (x *MagicWandSnapFunctionsContributor) Analyze(program *silver.Program) {
 x.requireOrdinaryMagicWandPreamble()
	// If there are not magic wands, do not add any definitions or axioms
	if !silver.Node_ExistsDefined[struct{}](program, func(n silver.Node) (struct{}, bool) {
		_, ok := n.(*silver.MagicWand)
		return struct{}{}, ok
	}) {
		return
	}

	x.collectedSorts = InsertionOrderedSetObj_Apply2[Sort](MagicWandSnapFunction)
	x.collectedFunctionDecls = x.preambleReader.ReadPreamble(x.fILE_DECLARATIONS())
}

/** Sorts to add to the preamble of the SMT proof script. */
func (x *MagicWandSnapFunctionsContributor) SortsAfterAnalysis() []Sort {
 x.requireOrdinaryMagicWandPreamble()
	return x.collectedSorts.Iterator()
}

/** Add all sorts needed to the preamble using `sink`. */
func (x *MagicWandSnapFunctionsContributor) DeclareSortsAfterAnalysis(sink ProverLike) {
 x.requireOrdinaryMagicWandPreamble()
	for _, s := range x.SortsAfterAnalysis() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

/** Add all symbols needed to the preamble using `sink`. */
func (x *MagicWandSnapFunctionsContributor) DeclareSymbolsAfterAnalysis(sink ProverLike) {
 x.requireOrdinaryMagicWandPreamble()
	x.emitPreambleLines(sink, x.collectedFunctionDecls)
}

/** Add all axioms needed to the preamble using `sink`. Currently, there are none. */
func (x *MagicWandSnapFunctionsContributor) EmitAxiomsAfterAnalysis(sink ProverLike) {}

/** Helper function to transform the lines returned by the `PreambleReader`. */
func (x *MagicWandSnapFunctionsContributor) extractPreambleLines(lines ...[]string) []string {
	return rt.Flatten(lines)
}

/** Helper function to emit all lines using `sink`. */
func (x *MagicWandSnapFunctionsContributor) emitPreambleLines(sink ProverLike, lines ...[]string) {
	for _, declaration := range lines {
		sink.Emit2(declaration)
	}
}

/* Lifetime */

func (x *MagicWandSnapFunctionsContributor) Reset() {
 x.requireOrdinaryMagicWandPreamble()
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []string{}
}

func (x *MagicWandSnapFunctionsContributor) Stop() {}

func (x *MagicWandSnapFunctionsContributor) Start() {}
