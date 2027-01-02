// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/ExclusiveArrayComponent.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package arrays

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ExclusiveArrayComponent is the Go port of the Scala trait ExclusiveArrayComponent extends Generator.
// Scala curried parameter lists are flattened to positional parameters in Go.
// Scala overloads of `update` are given descriptive names: Update (single element)
// and UpdateBatch (batch of elements); Go has no overloading.
type ExclusiveArrayComponent interface {
	library.Generator

	// Typ returns type of exclusive-array domain.
	Typ(t *ComponentParameter, ctx context.Context) vpr.Type

	// Create is the constructor of exclusive-array domain.
	Create(args []vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Get is the getter of exclusive-array domain.
	Get(base vpr.Exp, idx vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Update is the update function of shared-array domain (single element).
	Update(base vpr.Exp, idx vpr.Exp, newVal vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// UpdateBatch is the batch update function of shared-array domain (Scala overload
	// update(base, elems: Map, t)).
	UpdateBatch(base vpr.Exp, elems rt.Map[vpr.Exp, vpr.Exp], t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Length is the length of exclusive-array domain.
	Length(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// FromSeq returns an exclusive array from a sequence.
	FromSeq(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// ToSeq returns argument as sequence.
	ToSeq(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp
}
