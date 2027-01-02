// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/TranslatorConfig.scala.
//
// Provisional dependencies (unported, not yet present under port/src; import paths
// agreed with the integration owner conv-23c4e6eb4a1fdd63):
//   - gobra-direct/translator/encodings/combinators  (Scala DefaultEncoding, TypeEncoding)
//   - gobra-direct/translator/library/arrays         (Scala library.arrays.Arrays)
//   - gobra-direct/translator/library/conditions     (Scala library.conditions.Conditions)
//   - gobra-direct/translator/library/equality       (Scala library.equality.Equality)
//   - gobra-direct/translator/library/fields         (Scala library.fields.Fields)
//   - gobra-direct/translator/library/fixpoints      (Scala library.fixpoints.Fixpoint)
//   - gobra-direct/translator/library/multiplicity   (Scala library.multiplicity.SeqMultiplicity)
//   - gobra-direct/translator/library/options        (Scala library.options.Options)
//   - gobra-direct/translator/library/slices         (Scala library.slices.Slices)
//   - gobra-direct/translator/library/tos            (Scala library.tos.OptionToSeq, SeqToMultiset, SeqToSet)
//   - gobra-direct/translator/library/tuples         (Scala library.tuples.Tuples)
//   - gobra-direct/translator/library/unknowns       (Scala library.unknowns.UnknownValues)
//
// Interface assumptions: the Scala trait is modelled as a Go interface whose method
// names match the Scala member names, with the component types named as in their
// Scala packages. Concrete packages do not exist yet, so these names are not bound.
package context

import (
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/library/arrays"
	"gobra-direct/translator/library/conditions"
	"gobra-direct/translator/library/equality"
	"gobra-direct/translator/library/fields"
	"gobra-direct/translator/library/fixpoints"
	"gobra-direct/translator/library/multiplicity"
	"gobra-direct/translator/library/options"
	"gobra-direct/translator/library/slices"
	"gobra-direct/translator/library/tos"
	"gobra-direct/translator/library/tuples"
	"gobra-direct/translator/library/unknowns"
)

// TranslatorConfig mirrors the Scala trait viper.gobra.translator.context.TranslatorConfig.
type TranslatorConfig interface {
	// components
	Field() fields.Fields

	Array() arrays.Arrays

	SeqToSet() tos.SeqToSet

	SeqToMultiset() tos.SeqToMultiset

	SeqMultiplicity() multiplicity.SeqMultiplicity

	Option() options.Options

	OptionToSeq() tos.OptionToSeq

	Slice() slices.Slices

	Fixpoint() fixpoints.Fixpoint

	Tuple() tuples.Tuples

	Equality() equality.Equality

	Condition() conditions.Conditions

	UnknownValue() unknowns.UnknownValues

	// translators
	TypeEncoding() combinators.TypeEncoding

	DefaultEncoding() combinators.DefaultEncoding
}
