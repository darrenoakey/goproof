// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/InterfaceUtils.scala.
//
// Receiver annotations require reporting.SourceVerifierInfo to implement Silver Info.

package interfaces

import (
	"gobra-direct/ast/ast_internal/theory"
	"gobra-direct/reporting"
	"gobra-direct/translator/context"
	vpr "gobra-direct/viper/silver"
)

// InterfaceUtils bundles the interface, type and polymorphic value components.
type InterfaceUtils struct {
	Interfaces InterfaceComponent
	Types      TypeComponent
	Poly       PolymorphValueComponent
}

// ReceiverNotNil returns [x != nil: Interface{}].
func (u InterfaceUtils) ReceiverNotNil(recv vpr.Exp, pos vpr.Position, info *reporting.SourceVerifierInfo, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	// In Go, checking that an interface receiver is not nil never panics.
	return vpr.NewNot(
		vpr.NewEqCmp(recv, u.NilInterface(pos, info, errT, ctx), pos, info, errT),
		pos,
		info.CreateAnnotatedInfo(reporting.ReceiverNotNilCheckAnnotation{}),
		errT,
	)
}

// NilInterface returns the nil interface.
func (u InterfaceUtils) NilInterface(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	value := u.Poly.Box(vpr.NewNullLit(pos, info, errT), pos, info, errT, ctx)
	typ := u.Types.TypeApp(theory.NilHDSingleton, nil, pos, info, errT, ctx)
	return u.Interfaces.Create(value, typ, pos, info, errT, ctx)
}
