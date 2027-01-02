// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tos/OptionToSeq.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are supplied explicitly by callers.
package tos

import (
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// OptionToSeq mirrors trait OptionToSeq extends Generator.
type OptionToSeq interface {
	library.Generator

	// Create gives a Viper domain function application 'opt2seq(`exp`)'
	// for converting the option type expression `exp` to a sequence
	// of type `typ`. Here `exp` is assumed to be of type 'option[`typ`]',
	Create(exp vpr.Exp, typ vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp
}
