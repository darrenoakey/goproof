// Members that LSP4J generates for its data classes: equals, hashCode and toString. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"

	"gobra-direct/viper/rt"
)

// nonNull is the list for a slice that the caller built: no Scala collection is null, so nil is the empty list.
func nonNull[T any](list []T) []T {
	if list == nil {
		return []T{}
	}
	return list
}

// optionPointer is orNull for a nullable scalar.
func optionPointer[T any](o rt.Option[T]) *T {
	if v, ok := o.Unpack(); ok {
		return &v
	}
	return nil
}

// required is Preconditions.checkNotNull, which LSP4J applies to the @NonNull properties.
func required[T any](value *T, property string) *T {
	if value == nil {
		throw(nullPointer, "Property must not be null: "+property)
	}
	return value
}

func unbox(n *int) int {
	if n == nil {
		throw(nullPointer, "")
	}
	return *n
}

// dataEquals compares two data objects structurally. Different types are never equal.
func dataEquals(a, b any) bool { return reflect.DeepEqual(a, b) }

// dataHash is consistent with dataEquals: equal objects have the same text.
func dataHash(x any) int32 { return rt.Hash(rt.Str(x)) }

// dataString is the text of the Xtext ToStringBuilder, which LSP4J uses: one field on each line.
func dataString(x any) string {
	v := reflect.ValueOf(x)
	if v.IsNil() {
		return "null"
	}
	v = v.Elem()
	var out strings.Builder
	out.WriteString(v.Type().Name() + " [\n")
	for _, f := range jsonFields(v.Type()) {
		out.WriteString("  " + f.name + " = " + indented(fieldString(accessible(v.Field(f.index)))) + "\n")
	}
	out.WriteString("]")
	return out.String()
}

func indented(text string) string { return strings.ReplaceAll(text, "\n", "\n  ") }

var lineBreakEscaper = strings.NewReplacer("\n", "\\n", "\r", "\\r")

func fieldString(v reflect.Value) string {
	if isNull(v) {
		return "null"
	}
	if v.Kind() == reflect.Interface {
		return fieldString(v.Elem())
	}
	switch x := v.Interface().(type) {
	case json.RawMessage:
		return string(x)
	case string:
		return "\"" + lineBreakEscaper.Replace(x) + "\""
	case fmt.Stringer:
		return x.String()
	}
	switch v.Kind() {
	case reflect.Pointer:
		return fieldString(v.Elem())
	case reflect.Slice:
		var out strings.Builder
		out.WriteString("ArrayList (")
		for i := 0; i < v.Len(); i++ {
			if i > 0 {
				out.WriteString(",")
			}
			out.WriteString("\n  " + indented(fieldString(v.Index(i))))
		}
		out.WriteString("\n)")
		return out.String()
	}
	return rt.Str(v.Interface())
}

// plainString is String.valueOf: a string has no quotes and a list is written like a java.util.List.
func plainString(x any) string {
	if two, ok := x.(rt.Tuple2[int, int]); ok {
		return fmt.Sprintf("Tuples.Two [\n  first = %d\n  second = %d\n]", two.F1, two.F2)
	}
	v := reflect.ValueOf(x)
	if v.Kind() != reflect.Slice {
		if isNull(v) {
			return "null"
		}
		return rt.Str(x)
	}
	parts := make([]string, v.Len())
	for i := range parts {
		parts[i] = plainString(v.Index(i).Interface())
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
