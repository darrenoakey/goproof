// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Port of SequentialTypeEncodingCombiner.scala.
package combinators

import (
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
)

// SequentialTypeEncodingCombiner combines encodings by sequentially picking the first encoding that
// is defined on an argument.
type SequentialTypeEncodingCombiner struct {
	typeEncodingCombiner
}

// combine is Scala `def combine[X, Y](encodings: Vector[TypeEncoding])(get: TypeEncoding => (X ==> Y)): X ==> Y =
// PartialFunctionCombiner.combine(encodings map get)`.
func SequentialCombine[X, Y any](encodings []TypeEncoding, get func(TypeEncoding) rt.PF[X, Y]) rt.PF[X, Y] {
	return functionToPartialFunc(SequentialCombinePartialFunctions(encodings, func(t TypeEncoding) util.PartialFunction[X, Y] {
		return partialFuncToFunction(get(t))
	}))
}

// SequentialCombinePartialFunctions is the same `combine` for encodings given as util.PartialFunction.
func SequentialCombinePartialFunctions[X, Y any](encodings []TypeEncoding, get func(TypeEncoding) util.PartialFunction[X, Y]) util.PartialFunction[X, Y] {
	funcs := make([]util.PartialFunction[X, Y], 0, len(encodings))
	for _, enc := range encodings {
		funcs = append(funcs, get(enc))
	}
	return util.Combine(funcs)
}

// NewSequentialTypeEncodingCombiner mirrors `new SequentialTypeEncodingCombiner(encodings, defaults)`.
func NewSequentialTypeEncodingCombiner(encodings, defaults []TypeEncoding) *SequentialTypeEncodingCombiner {
	c := &SequentialTypeEncodingCombiner{}
	initializeCombiner(&c.typeEncodingCombiner, encodings, defaults, false, c)
	return c
}
