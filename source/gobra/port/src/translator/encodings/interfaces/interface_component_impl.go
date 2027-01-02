// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/InterfaceComponentImpl.scala.
//
// The context tuple generator must use the same flat Silver signature.

package interfaces

import (
	"gobra-direct/translator/context"
	vpr "gobra-direct/viper/silver"
)

// InterfaceComponentImpl is the tuple-based implementation of InterfaceComponent.
type InterfaceComponentImpl struct{}

var _ InterfaceComponent = InterfaceComponentImpl{}

// Typ returns the tuple type (polyType, dynTypeType).
func (InterfaceComponentImpl) Typ(polyType vpr.Type, dynTypeType vpr.Type, ctx context.Context) vpr.Type {
	return ctx.Tuple().Typ([]vpr.Type{polyType, dynTypeType})
}

// Create builds the tuple (polyVal, dynType) as an interface value.
func (InterfaceComponentImpl) Create(polyVal vpr.Exp, dynType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return ctx.Tuple().Create([]vpr.Exp{polyVal, dynType}, pos, info, errT)
}

// DynTypeOf extracts the dynamic type component (index 1 of 2) of an interface.
func (InterfaceComponentImpl) DynTypeOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return ctx.Tuple().Get(itf, 1, 2, pos, info, errT)
}

// PolyValOf extracts the polymorphic value component (index 0 of 2) of an interface.
func (InterfaceComponentImpl) PolyValOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return ctx.Tuple().Get(itf, 0, 2, pos, info, errT)
}
