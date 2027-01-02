// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/preds/DefuncComponent.scala.

package preds

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// DefuncComponent encodes first-class predicate values and their instances.
// A nil entry in the constructor arguments denotes an unapplied parameter.
type DefuncComponent interface {
	library.Generator
	Typ(ts []in.Type, ctx context.Context) vpr.Type
	Default(ts []in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
	Construct(predicate in.PredicateProxy, predTs []in.Type, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
	ID(predicate in.PredicateProxy, predTs []in.Type, pattern []bool, ctx context.Context) *big.Int
	Make(id *big.Int, args []vpr.Exp, resTs []in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
	Instance(base vpr.Exp, baseTs []in.Type, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.PredicateAccess
}

func construct(d DefuncComponent, predicate in.PredicateProxy, predTs []in.Type, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	pattern := ComputePattern(args)
	id := d.ID(predicate, predTs, pattern, ctx)
	resTs := ComputeConstructTs(predTs, pattern)
	var applied []vpr.Exp
	for _, arg := range args {
		if arg != nil {
			applied = append(applied, arg)
		}
	}
	return d.Make(id, applied, resTs, pos, info, errT, ctx)
}

// ComputePattern marks exactly the constructor positions left unapplied.
func ComputePattern(args []vpr.Exp) []bool {
	pattern := make([]bool, len(args))
	for i, arg := range args {
		pattern[i] = arg == nil
	}
	return pattern
}

func ComputeConstructTs(baseTs []in.Type, pattern []bool) []in.Type {
	return filterPatternTypes(baseTs, pattern, true)
}

func ComputeAppliedTs(baseTs []in.Type, pattern []bool) []in.Type {
	return filterPatternTypes(baseTs, pattern, false)
}

func filterPatternTypes(baseTs []in.Type, pattern []bool, unapplied bool) []in.Type {
	var result []in.Type
	for i := 0; i < len(baseTs) && i < len(pattern); i++ {
		if pattern[i] == unapplied {
			result = append(result, baseTs[i])
		}
	}
	return result
}
