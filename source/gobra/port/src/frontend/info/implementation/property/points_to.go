// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/PointsTo.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package property

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
)

// PointsTo is the Scala trait PointsTo. The Scala self type `this: TypeInfoImpl =>`
// becomes a field holding the TypeInfoImpl receiver, so every call keeps the same
// dynamic instance the mixin would have had.
type PointsTo struct {
	// Entity is TypeInfoImpl.entity: PIdnNode => Entity (NameResolution.scala).
	Entity func(ast.PIdnNode) st.Entity
}

// satisfies mirrors `f.lift(entity(n)).getOrElse(false)`: the partial function is
// applied to the resolved entity, and a result outside its domain is false.
func (p *PointsTo) satisfies(n ast.PIdnNode, f func(st.Entity) (bool, bool)) bool {
	if value, defined := f(p.Entity(n)); defined {
		return value
	}
	return false
}

// PointsToData mirrors `createBinaryProperty("use of a variable or constant"){ n =>
// satisfies(n){ case _: DataEntity => true } }`.
func (p *PointsTo) PointsToData() Property[ast.PIdnNode] {
	return CreateBinaryProperty[ast.PIdnNode]("use of a variable or constant", func(n ast.PIdnNode) bool {
		return p.satisfies(n, func(e st.Entity) (bool, bool) {
			if _, ok := e.(st.DataEntity); ok {
				return true, true
			}
			return false, false
		})
	})
}

// PointsToType mirrors `createBinaryProperty("use of a Type"){ n =>
// satisfies(n){ case _: TypeEntity => true } }`.
func (p *PointsTo) PointsToType() Property[ast.PIdnNode] {
	return CreateBinaryProperty[ast.PIdnNode]("use of a Type", func(n ast.PIdnNode) bool {
		return p.satisfies(n, func(e st.Entity) (bool, bool) {
			if _, ok := e.(st.TypeEntity); ok {
				return true, true
			}
			return false, false
		})
	})
}
