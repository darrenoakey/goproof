// Source: deps liftjson (library stand-in, not a Viper source file)

package liftjson

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"

	"gobra-direct/viper/rt"
)

// typeHintFieldName is Formats.typeHintFieldName.
const typeHintFieldName = "jsonClass"

// MappingException reports that a value and its JSON representation do not fit together.
type MappingException struct{ rt.Exception }

func NewMappingException(msg string, cause error) *MappingException {
	t := rt.NewThrowable("net.liftweb.json.MappingException", msg)
	t.Cause = cause
	return &MappingException{rt.Exception{Throwable: t}}
}

// Class describes a case class. It replaces the Class[_] that lift-json inspects by reflection.
type Class struct {
	name        string
	constructor reflect.Value
	params      []string
}

// NewClass takes the JVM class name, the Go constructor and the names of the constructor
// parameters. The class has to implement rt.Product with one element per parameter.
func NewClass(name string, constructor any, params ...string) *Class {
	c := reflect.ValueOf(constructor)
	if c.Kind() != reflect.Func || c.Type().IsVariadic() || c.Type().NumIn() != len(params) || c.Type().NumOut() != 1 {
		panic(rt.NewIllegalArgumentException(fmt.Sprintf("constructor %T of %s does not match its parameter names %v", constructor, name, params)))
	}
	return &Class{name, c, params}
}

func (c *Class) goType() reflect.Type { return c.constructor.Type().Out(0) }

// hint is ShortTypeHints.hintFor: the class name without its package.
func (c *Class) hint() string { return shortName(c.name) }

func shortName(className string) string { return className[strings.LastIndex(className, ".")+1:] }

// ShortTypeHints identifies classes by their short names and optionally
// replaces the serialization of some values.
type ShortTypeHints struct {
	hints       []*Class
	serialize   rt.PF[any, *JObject]
	deserialize rt.PF[rt.Tuple2[string, *JObject], any]
}

// NewShortTypeHints is new ShortTypeHints(hints) { override serialize, deserialize }. The argument of
// deserialize is the type hint of an object together with its other fields.
func NewShortTypeHints(hints []*Class, serialize rt.PF[any, *JObject], deserialize rt.PF[rt.Tuple2[string, *JObject], any]) *ShortTypeHints {
	return &ShortTypeHints{hints, serialize, deserialize}
}

// Formats is net.liftweb.json.Formats.
type Formats struct{ typeHints *ShortTypeHints }

// DefaultFormats has no type hints.
var DefaultFormats = &Formats{&ShortTypeHints{
	serialize:   rt.EmptyPF[any, *JObject](),
	deserialize: rt.EmptyPF[rt.Tuple2[string, *JObject], any](),
}}

// WithHints returns formats with the given type hints.
func (*Formats) WithHints(hints *ShortTypeHints) *Formats { return &Formats{hints} }

// Write is Serialization.write(a)(formats). classes describes case classes that have no type hint.
func Write(a any, formats *Formats, classes ...*Class) string {
	var b strings.Builder
	render(&b, extraction{formats.typeHints, classes}.decompose(a))
	return b.String()
}

// Read is Serialization.read[T](s)(formats). classes describes case classes that have no type hint.
// It panics with a ParseException or MappingException on failure.
func Read[T any](s string, formats *Formats, classes ...*Class) T {
	root := parse(s)
	value, thrown := rt.Try(func() T {
		var out T
		reflect.ValueOf(&out).Elem().Set(castTo(extraction{formats.typeHints, classes}.build(root, reflect.TypeFor[T]()), reflect.TypeFor[T]()))
		return out
	})
	switch thrown.(type) {
	case nil:
		return value
	case *MappingException, *rt.ClassCastException:
		// A ClassCastException stands for the one that the JVM throws at the first use of a value of the wrong
		// class, after read has returned it.
		panic(thrown)
	case *rt.AssertionError, *rt.NotImplementedError:
		// a java.lang.Error is not an Exception
		panic(thrown)
	}
	panic(NewMappingException("unknown error", thrown))
}

// extraction is the Extraction object for given formats and additional class descriptors.
type extraction struct {
	typeHints *ShortTypeHints
	classes   []*Class
}

func findClass(classes []*Class, t reflect.Type) *Class {
	for _, c := range classes {
		if c.goType() == t {
			return c
		}
	}
	return nil
}

// --- Extraction.decompose ---

func withTypeHint(hint string, o *JObject) *JObject {
	return NewJObject(rt.Prepend(NewJField(typeHintFieldName, NewJString(hint)), o.obj))
}

func isNull(a any) bool {
	v := reflect.ValueOf(a)
	return a == nil || v.Kind() == reflect.Pointer && v.IsNil()
}

func (x extraction) decompose(a any) JValue {
	// The patterns of serialize are type patterns, which do not match null.
	if isNull(a) {
		return JNull
	}
	if o, ok := x.typeHints.serialize(a); ok {
		if class := findClass(x.typeHints.hints, reflect.TypeOf(a)); class != nil {
			return withTypeHint(class.hint(), o)
		}
		return withTypeHint(shortName(rt.JavaClassName("", a)), o)
	}
	switch v := a.(type) {
	case JValue:
		return v
	case string:
		return NewJString(v)
	case bool:
		return NewJBool(v)
	case int:
		return NewJInt(big.NewInt(int64(v)))
	case int64:
		return NewJInt(big.NewInt(v))
	case *big.Int:
		return NewJInt(v)
	case float64:
		return NewJDouble(v)
	case rt.AnyMap:
		return NewJObject(rt.Map1(v.AnyEntries(), func(e rt.Tuple2[any, any]) *JField {
			name, ok := e.F1.(string)
			if !ok {
				panic(rt.NewMatchError(e))
			}
			return NewJField(name, x.decompose(e.F2))
		}))
	case rt.AnyOption:
		value, ok := v.AnyGet()
		if !ok {
			return JNothing
		}
		return x.decompose(value)
	}
	if elements, ok := rt.AsIterable(a); ok {
		return NewJArray(rt.Map1(elements, x.decompose))
	}
	return x.decomposeObject(a)
}

// decomposeObject writes the constructor parameters of a case class.
func (x extraction) decomposeObject(a any) JValue {
	product, ok := a.(rt.Product)
	if !ok {
		panic(NewMappingException(fmt.Sprintf("No information known about type %T", a), nil))
	}
	t, values := reflect.TypeOf(a), product.ProductElements()
	hinted := findClass(x.typeHints.hints, t)
	class := hinted
	if class == nil {
		class = findClass(x.classes, t)
	}
	var names []string
	if class != nil {
		names = class.params
	} else {
		names = storageFieldNames(t, len(values))
	}
	if len(names) != len(values) {
		panic(NewMappingException(fmt.Sprintf("%T has %d constructor parameters, but the names %v", a, len(values), names), nil))
	}
	fields := make([]*JField, len(values))
	for i, value := range values {
		fields[i] = NewJField(names[i], x.decompose(value))
	}
	if hinted != nil {
		return withTypeHint(hinted.hint(), NewJObject(fields))
	}
	return NewJObject(fields)
}

// storageFieldNames returns the parameter names of a translated case class without descriptor: its
// first n fields, not counting embedded ones, store the constructor parameters in source order.
func storageFieldNames(t reflect.Type, n int) []string {
	if t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	names := []string{}
	if t.Kind() != reflect.Struct {
		return names
	}
	for i := 0; i < t.NumField() && len(names) < n; i++ {
		if f := t.Field(i); !f.Anonymous && f.Name != "_" {
			names = append(names, strings.TrimSuffix(f.Name, "_"))
		}
	}
	return names
}

// --- Extraction.extract ---

var (
	anyMapType = reflect.TypeFor[rt.AnyMap]()
	bigIntType = reflect.TypeFor[*big.Int]()
)

// build converts root to a value for a target of type t; nil is null. As in lift-json, a value that a type hint
// selects need not fit the target; see instantiate and castTo.
func (x extraction) build(root JValue, t reflect.Type) any {
	switch {
	case t == bigIntType:
		return convert(root, t)
	case t.Kind() == reflect.Struct && t.Implements(anyMapType):
		return x.buildMap(root, t)
	case t.Kind() == reflect.Slice:
		return x.buildSlice(root, t)
	case t.Kind() == reflect.Pointer || t.Kind() == reflect.Interface:
		return x.buildObject(root, t)
	}
	return convert(root, t)
}

// convert is Extraction.convert: it builds a value of a primitive type.
func convert(root JValue, t reflect.Type) any {
	typed := func(v any) any { return reflect.ValueOf(v).Convert(t).Interface() }
	switch v := root.(type) {
	case *JInt:
		switch {
		case t == bigIntType:
			return v.num
		case t.Kind() == reflect.String:
			return typed(v.num.String())
		case t.Kind() == reflect.Int:
			return typed(int32(v.num.Int64())) // intValue
		case t.Kind() == reflect.Int64:
			return typed(v.num.Int64()) // longValue
		case t.Kind() == reflect.Float64:
			f, _ := new(big.Float).SetInt(v.num).Float64()
			return typed(f)
		}
	case *JDouble:
		switch t.Kind() {
		case reflect.String:
			return typed(rt.DoubleToString(v.num))
		case reflect.Float64:
			return typed(v.num)
		}
	case *JString:
		if t.Kind() == reflect.String {
			return typed(v.s)
		}
	case *JBool:
		if t.Kind() == reflect.Bool {
			return typed(v.value)
		}
	case *JNullT:
		return nil
	case *JNothingT:
		panic(NewMappingException("Did not find value which can be converted into "+className(t), nil))
	}
	panic(NewMappingException("Do not know how to convert "+rt.Str(root)+" into "+classString(t), nil))
}

// className is Class.getName for the JVM counterpart of a primitive type. The JVM names of other types are not
// known here, so their Go names stand in for them.
func className(t reflect.Type) string {
	switch {
	case t == bigIntType:
		return "scala.math.BigInt"
	case t.Kind() == reflect.String:
		return "java.lang.String"
	case t.Kind() == reflect.Bool:
		return "boolean"
	case t.Kind() == reflect.Int:
		return "int"
	case t.Kind() == reflect.Int64:
		return "long"
	case t.Kind() == reflect.Float64:
		return "double"
	}
	return strings.TrimPrefix(t.String(), "*")
}

// classString is Class.toString for the JVM counterpart of a type.
func classString(t reflect.Type) string {
	switch t.Kind() {
	case reflect.Bool, reflect.Int, reflect.Int64, reflect.Float64:
		return className(t)
	case reflect.Interface:
		return "interface " + className(t)
	}
	return "class " + className(t)
}

func (x extraction) buildMap(root JValue, t reflect.Type) any {
	o, ok := root.(*JObject)
	if !ok {
		panic(NewMappingException("Expected object but got "+rt.Str(root), nil))
	}
	m := reflect.Zero(t)
	signature := m.MethodByName("Updated").Type() // func(K, V) Map[K, V]
	if signature.In(0).Kind() != reflect.String {
		panic(rt.NewIllegalArgumentException("maps need string keys, but the type is " + t.String()))
	}
	for _, f := range o.obj {
		key := reflect.ValueOf(f.name).Convert(signature.In(0))
		value := castTo(x.build(f.value, signature.In(1)), signature.In(1))
		m = m.MethodByName("Updated").Call([]reflect.Value{key, value})[0]
	}
	return m.Interface()
}

func (x extraction) buildSlice(root JValue, t reflect.Type) any {
	out := reflect.MakeSlice(t, 0, 0)
	switch v := root.(type) {
	case *JArray:
		for _, element := range v.arr {
			out = reflect.Append(out, castTo(x.build(element, t.Elem()), t.Elem()))
		}
	case *JNothingT, *JNullT:
	default:
		panic(NewMappingException("Expected collection but got "+rt.Str(root)+" for root "+rt.Str(root)+" and mapping "+x.mapping(t.Elem()), nil))
	}
	return out.Interface()
}

// mapping is the toString of Meta.mappingOf(t). The constructors, which lift-json prints as well, are left out.
func (x extraction) mapping(t reflect.Type) string {
	switch {
	case t == bigIntType, t.Kind() != reflect.Struct && t.Kind() != reflect.Slice && t.Kind() != reflect.Pointer && t.Kind() != reflect.Interface:
		return "Value(" + classString(t) + ")"
	case t.Kind() == reflect.Slice:
		return "Col(TypeInfo(class scala.collection.immutable.List,None)," + x.mapping(t.Elem()) + ")"
	case t.Kind() == reflect.Struct && t.Implements(anyMapType):
		return "Dict(" + x.mapping(reflect.Zero(t).MethodByName("Updated").Type().In(1)) + ")"
	}
	name := classString(t)
	if class := x.findClass(t); class != nil {
		name = "class " + class.name
	}
	return "Constructor(TypeInfo(" + name + ",None),List())"
}

func (x extraction) findClass(t reflect.Type) *Class {
	if class := findClass(x.typeHints.hints, t); class != nil {
		return class
	}
	return findClass(x.classes, t)
}

func (x extraction) buildObject(root JValue, t reflect.Type) any {
	if root == JValue(JNull) {
		return nil
	}
	if o, ok := root.(*JObject); ok {
		if hint, fields, ok := splitTypeHint(o); ok {
			return x.buildWithTypeHint(hint, fields)
		}
	}
	if t.Kind() == reflect.Interface && t.NumMethod() == 0 {
		return plainValue(root)
	}
	class := x.findClass(t)
	if class == nil {
		panic(NewMappingException("No constructor for type "+classString(t)+", "+rt.Str(root), nil))
	}
	return x.instantiate(class, root)
}

// splitTypeHint returns the type hint of an object and its other fields.
func splitTypeHint(o *JObject) (string, *JObject, bool) {
	hints := rt.Filter(o.obj, func(f *JField) bool { return f.name == typeHintFieldName })
	if len(hints) == 0 {
		return "", nil, false
	}
	fields := rt.Filter(o.obj, func(f *JField) bool { return f.name != typeHintFieldName })
	hint := plainValue(hints[0].value)
	if hint == nil {
		panic(rt.NewThrowableOf("java.lang.NullPointerException", "")) // null.toString
	}
	return rt.Str(hint), NewJObject(fields), true
}

func (x extraction) buildWithTypeHint(hint string, o *JObject) any {
	if value, ok := x.typeHints.deserialize(rt.T2(hint, o)); ok {
		return value
	}
	for _, class := range x.typeHints.hints {
		if class.hint() == hint {
			return x.instantiate(class, o)
		}
	}
	panic(NewMappingException("Do not know how to deserialize '"+hint+"'", nil))
}

// assignable returns value as a value of type t, unless its type does not fit. null is the zero value of t, but
// does not fit a primitive type.
func assignable(value any, t reflect.Type) (reflect.Value, bool) {
	out := reflect.New(t).Elem()
	if value == nil {
		switch t.Kind() {
		case reflect.Bool, reflect.Int, reflect.Int64, reflect.Float64:
			return out, false
		}
		return out, true
	}
	v := reflect.ValueOf(value)
	if !v.Type().AssignableTo(t) {
		return out, false
	}
	out.Set(v)
	return out, true
}

// castTo returns value as an element of a collection. The JVM only notices a wrong class when the element is used;
// Go has to do so here.
func castTo(value any, t reflect.Type) reflect.Value {
	v, ok := assignable(value, t)
	if !ok {
		if value == nil {
			return v // unboxing null yields the default value
		}
		panic(rt.NewClassCastException("class " + valueClassName(value) + " cannot be cast to class " + className(t)))
	}
	return v
}

func (x extraction) instantiate(class *Class, root JValue) any {
	t := class.constructor.Type()
	args := make([]any, len(class.params))
	for i, name := range class.params {
		args[i] = x.buildArgument(lookup(root, name), name, t.In(i))
	}
	in := make([]reflect.Value, len(args))
	for i, arg := range args {
		v, ok := assignable(arg, t.In(i))
		if !ok {
			panic(class.mismatch(args))
		}
		in[i] = v
	}
	instance, thrown := rt.Try(func() any { return class.constructor.Call(in)[0].Interface() })
	if thrown != nil {
		panic(NewMappingException("An exception was thrown in the class constructor during extraction", thrown))
	}
	return instance
}

// buildArgument is mkValue for a parameter that is not optional.
func (x extraction) buildArgument(root JValue, path string, t reflect.Type) any {
	value, thrown := rt.Try(func() any { return x.build(root, t) })
	if e, ok := thrown.(*MappingException); ok {
		panic(NewMappingException("No usable value for "+path+"\n"+e.GetMessage(), e))
	}
	if thrown != nil {
		panic(thrown)
	}
	return value
}

// mismatch is the exception for arguments that the constructor of the class does not accept.
func (c *Class) mismatch(args []any) *MappingException {
	t := c.constructor.Type()
	values, types, params := make([]string, len(args)), make([]string, len(args)), make([]string, len(args))
	for i, arg := range args {
		values[i], types[i], params[i] = rt.Str(arg), valueClassName(arg), className(t.In(i))
	}
	return NewMappingException("Parsed JSON values do not match with class constructor\nargs="+strings.Join(values, ",")+
		"\narg types="+strings.Join(types, ",")+
		"\nconstructor=public "+c.name+"("+strings.Join(params, ",")+")",
		rt.NewIllegalArgumentException("argument type mismatch"))
}

// valueClassName is value.getClass.getName, with the Go name for types whose JVM name is not known here.
func valueClassName(value any) string {
	switch value.(type) {
	case nil:
		return "null"
	case bool:
		return "java.lang.Boolean"
	case int:
		return "java.lang.Integer"
	case int64:
		return "java.lang.Long"
	case float64:
		return "java.lang.Double"
	}
	return className(reflect.TypeOf(value))
}

// plainValue is JValue.values.
func plainValue(value JValue) any {
	switch v := value.(type) {
	case *JString:
		return v.s
	case *JBool:
		return v.value
	case *JInt:
		return v.num
	case *JDouble:
		return v.num
	case *JArray:
		return rt.Map1(v.arr, plainValue)
	case *JObject:
		return rt.MapOf(rt.Map1(v.obj, func(f *JField) rt.Tuple2[string, any] { return rt.T2(f.name, plainValue(f.value)) })...)
	default: // JNothing, JNull
		return nil
	}
}
