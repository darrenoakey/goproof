// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Scala StringContext interpolation adapter for mapped Gobra value types.
package util

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"
	"unicode/utf8"
)

type interpolationProduct interface {
	ProductPrefix() string
	ProductElements() []any
}

// scalaInterpolationChar is distinct from int32 (Scala Int).
// A surrogate cannot be represented as UTF-8 and must use a mapped Stringer.
type scalaInterpolationChar uint16

type scalaInterpolationUnit struct{}

type unsupportedScalaInterpolation struct{ typ reflect.Type }

func (e unsupportedScalaInterpolation) Error() string {
	return "unmapped Scala interpolation type: " + e.typ.String()
}

// partialFunctionInterpolation implements String.valueOf for the mapped
// null, integral primitive, boxed boolean, string, character, Unit, product,
// and custom toString representations. It deliberately does not substitute
// Go formatting for unavailable JVM representations.
func partialFunctionInterpolation(value any) string {
	if value == nil {
		return "null"
	}
	v := reflect.ValueOf(value)
	switch v.Kind() {
	case reflect.Chan, reflect.Func, reflect.Interface, reflect.Map, reflect.Pointer, reflect.Slice:
		if v.IsNil() {
			return "null"
		}
	}
	switch x := value.(type) {
	case fmt.Stringer:
		return x.String()
	case error:
		return x.Error()
	case scalaInterpolationUnit:
		return "()"
	case scalaInterpolationChar:
		if utf8.ValidRune(rune(x)) {
			return string(rune(x))
		}
		panic(unsupportedScalaInterpolation{v.Type()})
	case interpolationProduct:
		elements := x.ProductElements()
		if len(elements) == 0 {
			return x.ProductPrefix()
		}
		parts := make([]string, len(elements))
		for i, element := range elements {
			parts[i] = partialFunctionInterpolation(element)
		}
		return x.ProductPrefix() + "(" + strings.Join(parts, ",") + ")"
	}
	switch v.Kind() {
	case reflect.String:
		return v.String()
	case reflect.Bool:
		return strconv.FormatBool(v.Bool())
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return strconv.FormatInt(v.Int(), 10)
	}
	panic(unsupportedScalaInterpolation{v.Type()})
}
