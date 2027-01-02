// Stand-in for lift-json 3.5.0 as used by ViperServer. The API is documented in API.md.
//
// Source: deps liftjson (library stand-in, not a Viper source file)

package liftjson

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"gobra-direct/viper/rt"
)

// JValue is a JSON value: *JNothingT, *JNullT, *JString, *JDouble, *JInt, *JBool, *JArray or *JObject.
type JValue interface {
	rt.Product
	Is_JValue()
}

// JNothingT is the type of JNothing, the absent value. It is not rendered.
type JNothingT struct{ _ byte }

// JNullT is the type of JNull.
type JNullT struct{ _ byte }

var (
	JNothing = &JNothingT{}
	JNull    = &JNullT{}
)

type JString struct{ s string }
type JDouble struct{ num float64 }
type JInt struct{ num *big.Int }
type JBool struct{ value bool }
type JArray struct{ arr []JValue }
type JObject struct{ obj []*JField }

// JField is a field of a JObject. It is not a JValue.
type JField struct {
	name  string
	value JValue
}

func NewJString(s string) *JString                { return &JString{s} }
func NewJDouble(num float64) *JDouble             { return &JDouble{num} }
func NewJInt(num *big.Int) *JInt                  { return &JInt{num} }
func NewJBool(value bool) *JBool                  { return &JBool{value} }
func NewJArray(arr []JValue) *JArray              { return &JArray{arr} }
func NewJObject(obj []*JField) *JObject           { return &JObject{obj} }
func NewJField(name string, value JValue) *JField { return &JField{name, value} }

func (x *JString) S() string      { return x.s }
func (x *JDouble) Num() float64   { return x.num }
func (x *JInt) Num() *big.Int     { return x.num }
func (x *JBool) Value() bool      { return x.value }
func (x *JArray) Arr() []JValue   { return x.arr }
func (x *JObject) Obj() []*JField { return x.obj }
func (x *JField) Name() string    { return x.name }
func (x *JField) Value() JValue   { return x.value }

func (*JNothingT) Is_JValue() {}
func (*JNullT) Is_JValue()    {}
func (*JString) Is_JValue()   {}
func (*JDouble) Is_JValue()   {}
func (*JInt) Is_JValue()      {}
func (*JBool) Is_JValue()     {}
func (*JArray) Is_JValue()    {}
func (*JObject) Is_JValue()   {}

func (*JNothingT) ProductPrefix() string { return "JNothing" }
func (*JNullT) ProductPrefix() string    { return "JNull" }
func (*JString) ProductPrefix() string   { return "JString" }
func (*JDouble) ProductPrefix() string   { return "JDouble" }
func (*JInt) ProductPrefix() string      { return "JInt" }
func (*JBool) ProductPrefix() string     { return "JBool" }
func (*JArray) ProductPrefix() string    { return "JArray" }
func (*JObject) ProductPrefix() string   { return "JObject" }
func (*JField) ProductPrefix() string    { return "JField" }

func (*JNothingT) ProductElements() []any { return nil }
func (*JNullT) ProductElements() []any    { return nil }
func (x *JString) ProductElements() []any { return []any{x.s} }
func (x *JDouble) ProductElements() []any { return []any{x.num} }
func (x *JInt) ProductElements() []any    { return []any{x.num} }
func (x *JBool) ProductElements() []any   { return []any{x.value} }
func (x *JArray) ProductElements() []any  { return []any{x.arr} }
func (x *JObject) ProductElements() []any { return []any{x.obj} }
func (x *JField) ProductElements() []any  { return []any{x.name, x.value} }

// lookup is json \ name.
func lookup(json JValue, name string) JValue {
	switch found := findDirectByName([]JValue{json}, name); len(found) {
	case 0:
		return JNothing
	case 1:
		return found[0]
	default:
		return NewJArray(found)
	}
}

// findDirectByName finds the values of the fields called name in the objects xs and in the objects of the arrays xs.
func findDirectByName(xs []JValue, name string) []JValue {
	var found []JValue
	for _, x := range xs {
		switch x := x.(type) {
		case *JObject:
			for _, f := range x.obj {
				if f.name == name {
					found = append(found, f.value)
				}
			}
		case *JArray:
			found = append(found, findDirectByName(x.arr, name)...)
		}
	}
	return found
}

// --- Rendering ---

// render is compactRender. Fields and array elements that are JNothing are left out; elsewhere JNothing cannot be rendered.
func render(b *strings.Builder, value JValue) {
	switch x := value.(type) {
	case *JNothingT:
		panic(rt.NewRuntimeException("can't render 'nothing'"))
	case nil, *JNullT:
		b.WriteString("null")
	case *JString:
		renderString(b, x.s)
	case *JDouble:
		// RenderSpecialDoubleValuesAsNull
		if math.IsNaN(x.num) || math.IsInf(x.num, 0) {
			b.WriteString("null")
		} else {
			b.WriteString(rt.DoubleToString(x.num))
		}
	case *JInt, *JBool:
		b.WriteString(rt.Str(x.ProductElements()[0]))
	case *JArray:
		b.WriteByte('[')
		separator := ""
		for _, element := range x.arr {
			if element == JValue(JNothing) {
				continue
			}
			b.WriteString(separator)
			render(b, element)
			separator = ","
		}
		b.WriteByte(']')
	case *JObject:
		b.WriteByte('{')
		separator := ""
		for _, field := range x.obj {
			if field.value == JValue(JNothing) {
				continue
			}
			b.WriteString(separator)
			renderString(b, field.name)
			b.WriteByte(':')
			render(b, field.value)
			separator = ","
		}
		b.WriteByte('}')
	}
}

func renderString(b *strings.Builder, s string) {
	b.WriteByte('"')
	for _, c := range s {
		switch c {
		case '"':
			b.WriteString(`\"`)
		case '\\':
			b.WriteString(`\\`)
		case '\b':
			b.WriteString(`\b`)
		case '\f':
			b.WriteString(`\f`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		default:
			if c < 0x20 {
				fmt.Fprintf(b, `\u%04x`, c)
			} else {
				b.WriteRune(c)
			}
		}
	}
	b.WriteByte('"')
}
