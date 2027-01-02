// JSON encoding and decoding with the rules of Gson as configured by LSP4J. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"unicode/utf16"
	"unsafe"

	"gobra-direct/viper/rt"
)

// Gson reads and writes the private fields of a class under their own names, and the translated protocol classes keep
// their fields unexported. The codec does the same by reflection. A class that implements json.Marshaler or
// json.Unmarshaler is encoded or decoded by that method.

type jsonField struct {
	index    int
	name     string
	keepNull bool // the type adapter of the Java class writes null for this field instead of omitting it
}

var jsonFieldCache sync.Map // reflect.Type -> []jsonField

// jsonFields lists the fields of a struct type. A trailing underscore, which avoids a Go keyword, is not part of the
// JSON name; a json tag overrides the name. The tag option "null" sets keepNull.
func jsonFields(t reflect.Type) []jsonField {
	if cached, ok := jsonFieldCache.Load(t); ok {
		return cached.([]jsonField)
	}
	var fields []jsonField
	for i := 0; i < t.NumField(); i++ {
		f := t.Field(i)
		if f.Name == "_" {
			continue
		}
		name, option, _ := strings.Cut(f.Tag.Get("json"), ",")
		if name == "" {
			name = strings.TrimSuffix(f.Name, "_")
		}
		fields = append(fields, jsonField{index: i, name: name, keepNull: option == "null"})
	}
	jsonFieldCache.Store(t, fields)
	return fields
}

// accessible lifts the reflection restriction on an unexported field. The field must belong to an addressable struct.
func accessible(v reflect.Value) reflect.Value {
	if v.CanInterface() {
		return v
	}
	return reflect.NewAt(v.Type(), unsafe.Pointer(v.UnsafeAddr())).Elem()
}

// addressable returns v, or a copy of it that can be addressed.
func addressable(v reflect.Value) reflect.Value {
	if v.CanAddr() {
		return v
	}
	c := reflect.New(v.Type()).Elem()
	c.Set(v)
	return c
}

// isNull reports whether v stands for a Java null.
func isNull(v reflect.Value) bool {
	switch v.Kind() {
	case reflect.Invalid:
		return true
	case reflect.Pointer, reflect.Interface, reflect.Slice, reflect.Map, reflect.Func, reflect.Chan:
		return v.IsNil()
	case reflect.Int:
		_, ok := v.Interface().(protocolEnum)
		return ok && v.Int() == 0
	}
	return false
}

// lazyNumber is a java.lang.Number that Gson has read: it keeps its text.
type lazyNumber string

func (n lazyNumber) MarshalJSON() ([]byte, error) { return []byte(n), nil }

// encodeJSON is Gson.toJson(value).
func encodeJSON(value any) ([]byte, error) {
	var out bytes.Buffer
	if err := encodeValue(&out, reflect.ValueOf(value)); err != nil {
		return nil, err
	}
	return out.Bytes(), nil
}

// encodeValue writes an accessible value. A nil slice is an empty list here; struct fields that are nil are omitted
// before they get here.
func encodeValue(out *bytes.Buffer, v reflect.Value) error {
	if v.Kind() != reflect.Slice && isNull(v) {
		out.WriteString("null")
		return nil
	}
	if v.Kind() == reflect.Interface {
		return encodeValue(out, v.Elem())
	}
	switch x := v.Interface().(type) {
	case json.RawMessage:
		if len(x) == 0 {
			out.WriteString("null")
			return nil
		}
		return encodeRaw(out, x)
	case jsonDelegate:
		return encodeValue(out, reflect.ValueOf(x.jsonDelegate()))
	case rt.Tuple2[int, int]:
		fmt.Fprintf(out, "[%d,%d]", x.F1, x.F2)
		return nil
	case rt.AnyMap:
		return encodeMap(out, x)
	case json.Marshaler:
		encoded, err := x.MarshalJSON()
		if err != nil {
			return err
		}
		return encodeRaw(out, encoded)
	case error:
		encodeThrowable(out, x)
		return nil
	}
	switch v.Kind() {
	case reflect.Pointer:
		return encodeValue(out, v.Elem())
	case reflect.String:
		writeJSONString(out, v.String(), true)
		return nil
	case reflect.Bool:
		out.WriteString(strconv.FormatBool(v.Bool()))
		return nil
	case reflect.Float32, reflect.Float64:
		f := v.Float()
		if math.IsNaN(f) || math.IsInf(f, 0) {
			return rt.NewIllegalArgumentException(rt.DoubleToString(f) + " is not a valid double value as per JSON " +
				"specification. To override this behavior, use GsonBuilder.serializeSpecialFloatingPointValues() method.")
		}
		out.WriteString(rt.DoubleToString(f))
		return nil
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		out.WriteString(strconv.FormatInt(v.Int(), 10))
		return nil
	case reflect.Slice:
		out.WriteByte('[')
		for i := 0; i < v.Len(); i++ {
			if i > 0 {
				out.WriteByte(',')
			}
			if err := encodeValue(out, v.Index(i)); err != nil {
				return err
			}
		}
		out.WriteByte(']')
		return nil
	case reflect.Struct:
		return encodeStruct(out, addressable(v))
	}
	return fmt.Errorf("%s has no JSON form", v.Type())
}

// encodeRaw writes JSON text as Gson writes a JsonElement: members that are null are omitted.
func encodeRaw(out *bytes.Buffer, raw []byte) error {
	e, err := rt.Try(func() *jsonElement { return parseElement(newJSONReader(jsonText(raw))) })
	if err != nil {
		return err
	}
	e.write(out, elementStyle{html: true})
	return nil
}

func jsonText(raw []byte) []uint16 { return utf16.Encode([]rune(string(raw))) }

// messageOf is getMessage; "" stands for null.
func messageOf(err error) string {
	if e, ok := err.(interface{ GetMessage() string }); ok {
		return e.GetMessage()
	}
	return err.Error()
}

func causeOf(err error) error {
	if e, ok := err.(interface{ Unwrap() error }); ok {
		return e.Unwrap()
	}
	return nil
}

// encodeThrowable is ThrowableTypeAdapter.write.
func encodeThrowable(out *bytes.Buffer, err error) {
	message, cause := messageOf(err), causeOf(err)
	if message == "" && cause != nil {
		encodeThrowable(out, cause)
		return
	}
	out.WriteByte('{')
	if message != "" {
		out.WriteString(`"message":`)
		writeJSONString(out, message, true)
		if cause != nil && messageOf(cause) != "" && !strings.Contains(message, messageOf(cause)) {
			out.WriteString(`,"cause":`)
			encodeThrowable(out, cause)
		}
	}
	out.WriteByte('}')
}

func encodeStruct(out *bytes.Buffer, v reflect.Value) error {
	out.WriteByte('{')
	first := true
	for _, f := range jsonFields(v.Type()) {
		value := accessible(v.Field(f.index))
		if isNull(value) && !f.keepNull {
			continue
		}
		if err := encodeMember(out, &first, f.name, value); err != nil {
			return err
		}
	}
	out.WriteByte('}')
	return nil
}

func encodeMap(out *bytes.Buffer, m rt.AnyMap) error {
	out.WriteByte('{')
	first := true
	for _, e := range m.AnyEntries() {
		value := reflect.ValueOf(e.F2)
		if value.Kind() != reflect.Slice && isNull(value) {
			continue
		}
		if err := encodeMember(out, &first, rt.Str(e.F1), value); err != nil {
			return err
		}
	}
	out.WriteByte('}')
	return nil
}

func encodeMember(out *bytes.Buffer, first *bool, name string, value reflect.Value) error {
	if !*first {
		out.WriteByte(',')
	}
	*first = false
	writeJSONString(out, name, true)
	out.WriteByte(':')
	return encodeValue(out, value)
}

// prettyString is MessageJsonHandler.toString for JSON text that has only the nulls to be shown.
func prettyString(encoded []byte) string {
	e, err := rt.Try(func() *jsonElement { return parseElement(newJSONReader(jsonText(encoded))) })
	if err != nil {
		return string(encoded)
	}
	var out bytes.Buffer
	e.write(&out, elementStyle{nulls: true, html: true, pretty: true})
	return out.String()
}

var (
	rawMessageType = reflect.TypeFor[json.RawMessage]()
	offsetsType    = reflect.TypeFor[rt.Tuple2[int, int]]()
	lazyNumberType = reflect.TypeFor[lazyNumber]()
	versionedType  = reflect.TypeFor[*VersionedTextDocumentIdentifier]()
	nullJSON       = json.RawMessage("null")
)

// Decode is Gson.fromJson: it stores the JSON value in *target, including unexported fields. JSON null stores nil in a
// pointer. The error is the MessageIssueException with which LSP4J fails a request whose result has the wrong type.
func Decode[T any](raw json.RawMessage, target *T) error {
	_, err := rt.Try(func() bool {
		return fromJSON(newJSONReader(jsonText(raw)), reflect.ValueOf(target).Elem())
	})
	if e, ok := err.(*rt.Throwable); ok && e.Name == jsonSyntax {
		return newMessageIssueException()
	}
	return err
}

// gsonRead is Gson.fromJson(reader, type) for an adapter: read must consume one value. It reports false, without
// calling read, if the document is empty.
func gsonRead(in *jsonReader, read func()) (found bool) {
	lenient, empty := in.lenient, true
	in.lenient = true
	defer func() {
		in.lenient = lenient
		r := recover()
		if r == nil {
			return
		}
		if e, ok := r.(*rt.Throwable); ok {
			if e.Name == eofException && empty {
				found = false
				return
			}
			if hasClass(e, []string{eofException, malformedJson, illegalState}) {
				panic(causedBy(jsonSyntax, e))
			}
		}
		panic(r)
	}()
	in.peek()
	empty = false
	read()
	return true
}

// fromJSON stores the next value in the settable value v.
func fromJSON(in *jsonReader, v reflect.Value) bool {
	return gsonRead(in, func() { decodeValue(in, v) })
}

// decodeValue is TypeAdapter.read for the type of v. JSON null leaves a primitive unchanged, makes a string empty,
// because a Go string cannot be null, and sets everything else to null.
func decodeValue(in *jsonReader, v reflect.Value) {
	if v.Kind() == reflect.Pointer {
		decodePointer(in, v)
		return
	}
	token := in.peek()
	if token == tokenNull {
		in.nextNull()
		switch v.Kind() {
		case reflect.Bool, reflect.Int64, reflect.Float64, reflect.Struct:
		case reflect.Int, reflect.Int32:
			if _, ok := v.Interface().(protocolEnum); ok {
				v.SetZero()
			}
		default:
			v.SetZero()
		}
		return
	}
	switch v.Type() {
	case rawMessageType:
		v.SetBytes([]byte(parseElement(in).String()))
		return
	case lazyNumberType:
		if token != tokenNumber && token != tokenString {
			throw(jsonSyntax, "Expecting number, got: "+string(token)+"; at path "+in.path())
		}
		v.SetString(in.nextString())
		return
	case offsetsType:
		var offsets rt.Tuple2[int, int]
		in.beginArray()
		decodeValue(in, reflect.ValueOf(&offsets.F1).Elem())
		decodeValue(in, reflect.ValueOf(&offsets.F2).Elem())
		in.endArray()
		v.Set(reflect.ValueOf(offsets))
		return
	}
	if e, ok := v.Interface().(protocolEnum); ok {
		v.SetInt(int64(decodeEnum(in, token, e.protocolNames())))
		return
	}
	switch v.Kind() {
	case reflect.Interface:
		if v.NumMethod() != 0 {
			throw(jsonParse, v.Type().String()+" cannot be decoded")
		}
		v.Set(reflect.ValueOf(json.RawMessage(parseElement(in).String())))
	case reflect.Slice:
		decodeSlice(in, token, v)
	case reflect.Struct:
		decodeStruct(in, v)
	case reflect.String:
		if token == tokenBoolean {
			v.SetString(strconv.FormatBool(in.nextBoolean()))
		} else {
			v.SetString(in.nextString())
		}
	case reflect.Bool:
		if token == tokenString {
			v.SetBool(strings.EqualFold(in.nextString(), "true"))
		} else {
			v.SetBool(in.nextBoolean())
		}
	case reflect.Int, reflect.Int32:
		defer rethrowAsSyntax(numberFormat)
		v.SetInt(int64(in.nextInt()))
	case reflect.Int64:
		defer rethrowAsSyntax(numberFormat)
		v.SetInt(in.nextLong())
	case reflect.Float64:
		v.SetFloat(in.nextDouble())
	default:
		throw(jsonParse, v.Type().String()+" cannot be decoded")
	}
}

// decodeEnum is EnumTypeAdapter.read: a number or the name of the constant. An unknown value is null.
func decodeEnum(in *jsonReader, token jsonToken, names []string) int {
	var number int
	if token == tokenNumber {
		number = in.nextInt()
	} else {
		text := in.nextString()
		n, err := strconv.ParseInt(text, 10, 32)
		if err != nil {
			for i, name := range names {
				if name == text {
					return i + 1
				}
			}
			return 0
		}
		number = int(n)
	}
	if number < 0 || number > len(names) {
		return 0
	}
	return number
}

func decodePointer(in *jsonReader, v reflect.Value) {
	if in.peek() == tokenNull {
		// VersionedTextDocumentIdentifierTypeAdapter returns null without consuming it, so the enclosing object fails.
		if v.Type() != versionedType {
			in.nextNull()
		}
		v.SetZero()
		return
	}
	target := reflect.New(v.Type().Elem())
	switch x := target.Interface().(type) {
	case jsonDecoder:
		x.decodeJSON(in)
	case json.Unmarshaler:
		if err := x.UnmarshalJSON([]byte(parseElement(in).String())); err != nil {
			panic(causedBy(jsonSyntax, err))
		}
	default:
		decodeValue(in, target.Elem())
	}
	v.Set(target)
}

// decodeSlice is CollectionTypeAdapter.read: a value that is not an array is the only element.
func decodeSlice(in *jsonReader, token jsonToken, v reflect.Value) {
	list := reflect.MakeSlice(v.Type(), 0, 0)
	add := func() {
		element := reflect.New(v.Type().Elem()).Elem()
		decodeValue(in, element)
		list = reflect.Append(list, element)
	}
	if token == tokenBeginArray {
		in.beginArray()
		for in.hasNext() {
			add()
		}
		in.endArray()
	} else {
		add()
	}
	v.Set(list)
}

// decodeStruct is the read method of ReflectiveTypeAdapterFactory. Unknown members are skipped.
func decodeStruct(in *jsonReader, v reflect.Value) {
	fields := jsonFields(v.Type())
	in.beginObject()
members:
	for in.hasNext() {
		name := in.nextName()
		for _, f := range fields {
			if f.name == name {
				decodeValue(in, accessible(v.Field(f.index)))
				continue members
			}
		}
		in.skipValue()
	}
	in.endObject()
}
