// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/structs/ExclusiveStructComponent.scala.
//
// Provisional dependencies (unported, not yet present under port/src):
//   - gobra-direct/ast/ast_internal            (Scala viper.gobra.ast.internal, `in`)
//   - gobra-direct/translator/context      (Scala translator.context.Context)
//   - gobra-direct/translator/library      (Scala translator.library.Generator)
//   - gobra-direct/viper/silver        (Scala viper.silver.ast, `vpr`)
//   - ComponentParameter from StructEncoding.scala (same package; see struct_encoding.go)
package structs

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// ExclusiveStructComponent is the Go port of the Scala trait ExclusiveStructComponent extends Generator.
// Scala curried parameter lists are flattened to positional parameters in Go.
type ExclusiveStructComponent interface {
	library.Generator

	// Typ returns type of exclusive-struct domain.
	Typ(t ComponentParameter, ctx context.Context) vpr.Type

	// Create is the constructor of exclusive-struct domain.
	Create(args []vpr.Exp, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Get is the getter of exclusive-struct domain.
	Get(base vpr.Exp, idx int, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Update is the update function of exclusive-struct domain.
	//
	// The default implementation is:
	// update(e, i, v, n) -> create( get(e, 0, n), ..., get(e, i-1, n), v, get(e, i+1, n), ..., get(e, n-1, n) )
	Update(base vpr.Exp, idx int, newVal vpr.Exp, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp
}

// exclusiveStructComponent is the Go port of the Scala trait's default method `update`. Go has no
// default interface methods, so implementations embed exclusiveStructComponent to inherit Update
// and only provide Typ, Create and Get (the Scala `new ExclusiveStructComponent { ... }` syntax).
type exclusiveStructComponent struct{}

// Update is the Go port of the default:
//
//	update(e, i, v, n) -> create( get(e, 0, n), ..., get(e, i-1, n), v, get(e, i+1, n), ..., get(e, n-1, n) )
//
// self is the enclosing component, i.e. the receiver of `create` and `get` in the Scala body.
func (exclusiveStructComponent) Update(self ExclusiveStructComponent, base vpr.Exp, idx int, newVal vpr.Exp, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	lowerArgs := make([]vpr.Exp, 0, idx)
	for l := 0; l < idx; l++ {
		lowerArgs = append(lowerArgs, self.Get(base, l, t, src, ctx))
	}
	higherArgs := make([]vpr.Exp, 0, len(t)-idx-1)
	for l := idx + 1; l < len(t); l++ {
		higherArgs = append(higherArgs, self.Get(base, l, t, src, ctx))
	}
	// lowerArgs ++ (newVal +: higherArgs)
	args := make([]vpr.Exp, 0, len(t))
	args = append(args, lowerArgs...)
	args = append(args, newVal)
	args = append(args, higherArgs...)
	return self.Create(args, t, src, ctx)
}
