// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/TypeComponent.scala.
//
// The shared library.Generator must use flat Silver members.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, empty args) are not
// expressible in Go; callers pass them explicitly.
package interfaces

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/ast/ast_internal/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// TypeComponent encodes Gobra types as Viper expressions.
type TypeComponent interface {
	library.Generator

	// Typ returns the type of Viper expressions encoding Gobra types.
	Typ(ctx context.Context) vpr.Type

	// TypeToExpr translates Gobra types into Viper type expressions.
	TypeToExpr(typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// GenPreciseEqualityAxioms generates precise equality axioms for typ.
	GenPreciseEqualityAxioms(typ in.Type, ctx context.Context)

	// BehavioralSubtype is the behavioral subtype relation.
	BehavioralSubtype(subType vpr.Exp, superType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// IsComparableType is a function returning whether a type is comparable.
	IsComparableType(typ vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// TypeApp is the constructor for Viper type expressions.
	TypeApp(head theory.TypeHead, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
}
