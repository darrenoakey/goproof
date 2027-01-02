// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Port of SafeTypeEncodingCombiner.scala.
package combinators

import (
	"fmt"
	"reflect"
	"strings"

	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
)

// SafeTypeEncodingCombiner combines encodings by sequentially picking the first encoding that is
// defined on an argument. An error is thrown if more than one encoding is defined on an argument.
type SafeTypeEncodingCombiner struct {
	typeEncodingCombiner
}

// combine is Scala `def combine[X, Y](encodings: Vector[TypeEncoding])(get: TypeEncoding => (X ==> Y)): X ==> Y =
// PartialFunctionCombiner.combineWithErrorMsg(encodings)(get){ case (arg, encodings) => ... }`.
func SafeCombine[X, Y any](encodings []TypeEncoding, get func(TypeEncoding) rt.PF[X, Y]) rt.PF[X, Y] {
	return functionToPartialFunc(SafeCombinePartialFunctions(encodings, func(t TypeEncoding) util.PartialFunction[X, Y] {
		return partialFuncToFunction(get(t))
	}))
}

// SafeCombinePartialFunctions is the same `combine` for encodings given as util.PartialFunction.
func SafeCombinePartialFunctions[X, Y any](encodings []TypeEncoding, get func(TypeEncoding) util.PartialFunction[X, Y]) util.PartialFunction[X, Y] {
	errorMsg := func(arg X, supporting []TypeEncoding) {
		names := make([]string, 0, len(supporting))
		for _, enc := range supporting {
			names = append(names, reflect.TypeOf(enc).String())
		}
		gobrautil.Violation("Argument " + scalaToString(arg) + " is supported by more than one encoding: " + strings.Join(names, ", "))
	}
	return util.CombineWithErrorMsg(encodings, get, errorMsg)
}

// NewSafeTypeEncodingCombiner mirrors `new SafeTypeEncodingCombiner(encodings, defaults)`.
func NewSafeTypeEncodingCombiner(encodings, defaults []TypeEncoding) *SafeTypeEncodingCombiner {
	c := &SafeTypeEncodingCombiner{}
	initializeCombiner(&c.typeEncodingCombiner, encodings, defaults, true, c)
	return c
}

func scalaToString(arg any) string {
	if arg == nil {
		return "null"
	}
	return fmt.Sprint(arg)
}
