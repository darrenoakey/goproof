// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/Info.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// This file holds only the constructor seam through which Info.scala reaches TypeInfoImpl. The
// orchestration of Info.scala (Check, Context, CycleChecker, ...) is package
// frontend/info/context, because it uses package reporting, whose messages carry a TypeInfo.
// No file of this package may import reporting.
package info

import (
	"gobra-direct/frontend"
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
)

// TypeInfoImpl is the part of implementation.TypeInfoImpl that Info.scala uses.
type TypeInfoImpl interface {
	TypeInfo
	separation.GhostClassifier
	// Errors mirrors `lazy val errors: Messages` (Errors.scala).
	Errors() []sourcebase.Message
}

// NewTypeInfoImpl is `new TypeInfoImpl(tree, dependentTypeInfo, isMainContext)(config)`.
// Package implementation imports this package, so it has to assign its constructor here
// during initialization. Type-checking before that is a violation.
var NewTypeInfoImpl func(tree GoTree, dependentTypeInfo map[frontend.AbstractImport]ExternalTypeInfo, isMainContext bool, config frontend.Config) TypeInfoImpl
