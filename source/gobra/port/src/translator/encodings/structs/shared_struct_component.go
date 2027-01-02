// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/structs/SharedStructComponent.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - ComponentParameter, cptParam, structMeta and structSequence are in struct_encoding.go.
//   - Scala curried parameter lists are flattened to positional parameters.
package structs

import (
	"fmt"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	vpr "gobra-direct/viper/silver"
)

// SharedStructComponent is the Scala trait SharedStructComponent extends Generator.
type SharedStructComponent interface {
	library.Generator

	// Typ returns type of shared-struct domain.
	Typ(t ComponentParameter, ctx context.Context) vpr.Type

	// Get is the getter of shared-struct domain.
	Get(base vpr.Exp, idx int, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// ConvertToExclusive encodes the conversion from a shared value to an exclusive value.
	// All permissions involved in the conversion should be returned by AddressFootprint.
	//
	// The default implementation is:
	// Convert[loc: Struct{F}@] -> create_ex_struct( R[loc.f] | f in F )
	ConvertToExclusive(loc in.Location, ctx context.Context, ex ExclusiveStructComponent) util.CodeWriter[vpr.Exp]

	// AddressFootprint encodes the permissions for all addresses of a shared type,
	// i.e. all permissions involved in converting the shared location to an exclusive value (ConvertToExclusive).
	// An encoding for type T should be defined at all shared locations of type T.
	//
	// The default implementation is:
	// Footprint[loc: Struct{F}@] -> AND f in F: Footprint[loc.f]
	AddressFootprint(loc in.Location, perm in.Expr, ctx context.Context) util.CodeWriter[vpr.Exp]
}

// sharedStructComponent carries the trait's two default methods. Implementations embed it, and
// override a default by declaring the method themselves. The defaults call no other method of the
// component, so they need no reference to the embedding type.
type sharedStructComponent struct{}

// ConvertToExclusive is the default implementation of SharedStructComponent.ConvertToExclusive.
func (sharedStructComponent) ConvertToExclusive(loc in.Location, ctx context.Context, ex ExclusiveStructComponent) util.CodeWriter[vpr.Exp] {
	fs := sharedStructFields(loc, ctx)
	vti := cptParam(fs, ctx)
	return util.CodePure(util.FlatMap(util.CodeBindExpr(loc, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Exp] {
		args := structSequence(fs, func(f *in.Field) util.CodeWriter[vpr.Exp] {
			return ctx.Expression(in.NewFieldRef(x, f, loc.GetInfo()))
		})
		return util.Map(args, func(args []vpr.Exp) vpr.Exp { return ex.Create(args, vti, loc, ctx) })
	}))
}

// AddressFootprint is the default implementation of SharedStructComponent.AddressFootprint.
func (sharedStructComponent) AddressFootprint(loc in.Location, perm in.Expr, ctx context.Context) util.CodeWriter[vpr.Exp] {
	fs := sharedStructFields(loc, ctx)
	pos, info, errT := structMeta(loc)
	return util.CodePure(util.FlatMap(util.CodeBindExpr(loc, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Exp] {
		parts := structSequence(fs, func(f *in.Field) util.CodeWriter[vpr.Exp] {
			return ctx.Footprint(in.NewFieldRef(x, f, loc.GetInfo()), perm)
		})
		return util.Map(parts, func(parts []vpr.Exp) vpr.Exp { return util.BigAnd(parts, pos, info, errT) })
	}))
}

// sharedStructFields is the pattern `loc :: ctx.Struct(fs) / Shared` of both defaults. Any other
// location is a violation.
func sharedStructFields(loc in.Location, ctx context.Context) []*in.Field {
	fs, ok := context.MatchStruct(ctx, loc.GetTyp())
	if !ok || loc.GetTyp().GetAddressability() != theory.Shared {
		gobrautil.Violation(fmt.Sprintf("expected struct, but got %v", loc.GetTyp()))
	}
	return fs
}
