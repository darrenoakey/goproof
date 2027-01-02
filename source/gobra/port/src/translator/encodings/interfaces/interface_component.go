// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/InterfaceComponent.scala.
//
// Silver types use the flat package; the tuple implementation is in InterfaceComponentImpl.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are not
// expressible in Go; callers pass them explicitly.
package interfaces

import (
	"gobra-direct/translator/context"
	vpr "gobra-direct/viper/silver"
)

// InterfaceComponent encodes Gobra interface values as Viper expressions.
type InterfaceComponent interface {
	// Typ returns type of an interface.
	Typ(polyType vpr.Type, dynTypeType vpr.Type, ctx context.Context) vpr.Type

	// Create creates an interface.
	Create(polyVal vpr.Exp, dynType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// DynTypeOf returns dynamic type of an interface.
	DynTypeOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// PolyValOf returns polymorphic value of an interface.
	PolyValOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
}
