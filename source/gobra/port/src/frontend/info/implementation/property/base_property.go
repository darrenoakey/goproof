// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/BaseProperty.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package property

import (
	"fmt"
	"reflect"
	"strings"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

// PropertyResult mirrors the Scala case class PropertyResult(opt: Option[Vector[String]]).
// A nil reasons slice is Scala's None; Some(empty) is represented by errorProp with an
// empty, non-nil vector, so Holds must test the nil marker and not the length.
type PropertyResult struct {
	reasons []string
	failed  bool
}

const propertyResultNewLine = "\n\t"

func NewPropertyResult(reasons []string, failed bool) PropertyResult {
	return PropertyResult{reasons: reasons, failed: failed}
}

func (r PropertyResult) Reasons() ([]string, bool) { return r.reasons, r.failed }

// AsError mirrors opt.fold(noMessages)(msgs => message(src, ...)).
func (r PropertyResult) AsError(src ast.PNode) []sourcebase.Message {
	if !r.failed {
		return nil
	}
	msgs := r.reasons
	var text string
	switch len(msgs) {
	case 0:
		text = ""
	case 1:
		text = msgs[0]
	default:
		// Scala mkString(start, sep, ""): the prefix also precedes the first message.
		prefix := propertyResultNewLine + "error: "
		text = "multiple errors:" + prefix + strings.Join(msgs, prefix)
	}
	return sourcebase.ErrorMessage(src, text, true)
}

// AsReason mirrors opt.fold(noMessages)(reasons => message(src, msg + mkString(...))).
// msg is passed by closure so that, as in Scala, it is only evaluated when there are reasons.
func (r PropertyResult) AsReason(src ast.PNode, msg func() string) []sourcebase.Message {
	if !r.failed {
		return nil
	}
	return sourcebase.ErrorMessage(src, r.withReasons(msg), true)
}

// AsResult mirrors opt.fold(successProp)(reasons => failedProp(msg + mkString(...))).
func (r PropertyResult) AsResult(msg func() string) PropertyResult {
	if !r.failed {
		return SuccessProp()
	}
	return FailedProp(func() string { return r.withReasons(msg) }, true)
}

// withReasons is the text shared by asReason and asResult: msg alone without reasons, otherwise
// msg + reasons.mkString(start, sep, ""), where the prefix also precedes the first reason.
func (r PropertyResult) withReasons(msg func() string) string {
	if len(r.reasons) == 0 {
		return msg()
	}
	prefix := propertyResultNewLine + "reason: "
	return msg() + prefix + strings.Join(r.reasons, prefix)
}

func (r PropertyResult) Holds() bool { return !r.failed }

func (r PropertyResult) And(other PropertyResult) PropertyResult {
	switch {
	case r.failed && other.failed:
		joined := make([]string, 0, len(r.reasons)+len(other.reasons))
		joined = append(joined, r.reasons...)
		joined = append(joined, other.reasons...)
		return PropertyResult{reasons: joined, failed: true}
	case r.failed:
		return r
	case other.failed:
		return other
	default:
		return r
	}
}

// Or mirrors Scala: Some and Some concatenates both reason vectors, otherwise None.
func (r PropertyResult) Or(other PropertyResult) PropertyResult {
	if r.failed && other.failed {
		joined := make([]string, 0, len(r.reasons)+len(other.reasons))
		joined = append(joined, r.reasons...)
		joined = append(joined, other.reasons...)
		return PropertyResult{reasons: joined, failed: true}
	}
	return SuccessProp()
}

// Distinct mirrors Vector.distinct: keeps the first occurrence of every element.
func (r PropertyResult) Distinct() PropertyResult {
	if !r.failed {
		return r
	}
	seen := make(map[string]struct{}, len(r.reasons))
	out := make([]string, 0, len(r.reasons))
	for _, reason := range r.reasons {
		if _, dup := seen[reason]; dup {
			continue
		}
		seen[reason] = struct{}{}
		out = append(out, reason)
	}
	return PropertyResult{reasons: out, failed: true}
}

// BigAnd folds And over xs starting from successProp, in order.
func BigAnd(xs []PropertyResult) PropertyResult {
	result := SuccessProp()
	for _, x := range xs {
		result = result.And(x)
	}
	return result
}

// PropForall folds And over the property results of base, in order.
func PropForall[A any](base []A, prop Property[A]) PropertyResult {
	result := SuccessProp()
	for _, a := range base {
		result = result.And(prop.Result(a))
	}
	return result
}

func SuccessProp() PropertyResult { return PropertyResult{} }

// FailedProp mirrors PropertyResult(if (cond) Some(Vector(label)) else None). label is a
// by-name argument in Scala and is only evaluated when cond holds.
func FailedProp(label func() string, cond bool) PropertyResult {
	if cond {
		return PropertyResult{reasons: []string{label()}, failed: true}
	}
	return SuccessProp()
}

// FailedPropFromMessages mirrors PropertyResult(if (msgs.isEmpty) None else Some(msgs)).
func FailedPropFromMessages(msgs []string) PropertyResult {
	if len(msgs) == 0 {
		return SuccessProp()
	}
	return PropertyResult{reasons: append([]string(nil), msgs...), failed: true}
}

// ErrorProp mirrors PropertyResult(Some(msgs)): it always fails, even with no reasons.
func ErrorProp(msgs []string) PropertyResult {
	return PropertyResult{reasons: append([]string(nil), msgs...), failed: true}
}

// Property mirrors case class Property[A](gen: A => PropertyResult) extends (A => Boolean).
type Property[A any] struct {
	gen func(A) PropertyResult
}

func NewProperty[A any](gen func(A) PropertyResult) Property[A] { return Property[A]{gen: gen} }

func (p Property[A]) Result(n A) PropertyResult { return p.gen(n) }

func (p Property[A]) Errors(n A, src ast.PNode) []sourcebase.Message {
	return p.Result(n).AsError(src)
}

// Apply is the function side of Property: result(n).holds.
func (p Property[A]) Apply(n A) bool { return p.Result(n).Holds() }

// PropertyBefore mirrors `def before[Z](f: Z => A): Property[Z] = Property[Z](n => gen(f(n)))`
// (BaseProperty.scala:89). It is a package-level function because Go has no type parameters on methods;
// the receiver becomes the first argument.
func PropertyBefore[Z any, A any](p Property[A], f func(Z) A) Property[Z] {
	return NewProperty[Z](func(n Z) PropertyResult { return p.gen(f(n)) })
}

func CreateProperty[A any](gen func(A) PropertyResult) Property[A] { return NewProperty[A](gen) }

func CreateFlatProperty[A any](msg func(A) string, check func(A) bool) Property[A] {
	return CreateProperty[A](func(n A) PropertyResult {
		return FailedProp(func() string { return "property error: " + msg(n) }, !check(n))
	})
}

func CreateFlatPropertyWithReason[A any](msg func(A) string, check func(A) PropertyResult) Property[A] {
	return CreateProperty[A](func(n A) PropertyResult {
		return check(n).AsResult(func() string { return "property error: " + msg(n) })
	})
}

// CreateBinaryProperty mirrors createFlatProperty((n: A) => s"got $n that is not $name")(check).
// The Scala interpolation uses the argument's toString; value is rendered with fmt.Sprint,
// which matches Scala's case-class toString only for types that implement Stringer or
// whose Go struct mirrors the Scala constructor. Callers that need exact text must pass
// a type whose String method reproduces Scala's rendering.
// renderPropertyArg reproduces Scala string interpolation of a value: it uses the
// value's toString when the dynamic type defines one (fmt.Stringer), and otherwise
// formats it like Scala's default toString would render a non-case-class object,
// which is the only honest rendering available for Go values without a String method.
// A nil interface, pointer, slice or map renders as "null", as in Scala.
func renderPropertyArg(n any) string {
	if n == nil {
		return "null"
	}
	v := reflect.ValueOf(n)
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface, reflect.Slice, reflect.Map, reflect.Func, reflect.Chan:
		if v.IsNil() {
			return "null"
		}
	}
	if s, ok := n.(fmt.Stringer); ok {
		return s.String()
	}
	switch v.Kind() {
	case reflect.String:
		return v.String()
	case reflect.Bool, reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.Float32, reflect.Float64:
		return fmt.Sprint(n)
	}
	return fmt.Sprintf("%s@%x", v.Type().String(), reflectValueIdentity(v))
}

// reflectValueIdentity stands in for Scala's identity hash code in the default
// toString (ClassName@hexIdentityHash). Go has no identity hash; the value's
// in-memory words are the closest available distinguishing representation.
func reflectValueIdentity(v reflect.Value) uintptr {
	if v.Kind() == reflect.Pointer || v.Kind() == reflect.Map || v.Kind() == reflect.Func || v.Kind() == reflect.Chan {
		return v.Pointer()
	}
	if v.CanAddr() {
		return v.UnsafeAddr()
	}
	return 0
}

func CreateBinaryProperty[A any](name string, check func(A) bool) Property[A] {
	return CreateFlatProperty[A](func(n A) string { return "got " + renderPropertyArg(n) + " that is not " + name }, check)
}
