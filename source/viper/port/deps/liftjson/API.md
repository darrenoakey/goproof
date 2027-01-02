# deps/liftjson — stand-in for lift-json 3.5.0

Go package `liftjson` at import path `gobra-direct/viper/deps/liftjson`.
Used only by ViperServer `core/ViperCache.scala` (package `net.liftweb.json`).
Compared with the sources of net.liftweb lift-json 3.5.0 on 2026-12-29 (by reading; nothing was compiled or run).
Files: `values.go` (JsonAST), `parser.go` (JsonParser), `serialization.go` (Serialization, Extraction, ShortTypeHints).

## Values (values.go)

`JValue` is implemented by `JNothing`, `JNull` (singletons), `*JString`, `*JDouble`, `*JInt`, `*JBool`, `*JArray`, `*JObject`.

| Scala | Go |
|---|---|
| `JString(s)`, `.s` | `NewJString(string)`, `.S()` |
| `JInt(n)`, `.num` | `NewJInt(*big.Int)`, `.Num()` |
| `JDouble(d)`, `.num` | `NewJDouble(float64)`, `.Num()` |
| `JBool(b)`, `.value` | `NewJBool(bool)`, `.Value()` |
| `JArray(xs)`, `.arr` | `NewJArray([]JValue)`, `.Arr()` |
| `JObject(fs)`, `.obj` | `NewJObject([]*JField)`, `.Obj()` |
| `JField(n, v)`, `.name`, `.value` | `NewJField(string, JValue)`, `.Name()`, `.Value()`; not a `JValue` |

Extractor patterns are type assertions, e.g. `v.(*liftjson.JString)`. All values implement `rt.Product`.

## Serialization (serialization.go)

| Scala | Go |
|---|---|
| `DefaultFormats.withHints(h)` | `DefaultFormats.WithHints(*ShortTypeHints) *Formats` |
| `new ShortTypeHints(classes) { override serialize; override deserialize }` | `NewShortTypeHints([]*Class, serialize, deserialize)` |
| `serialize: PartialFunction[Any, JObject]` | `func(any) (*JObject, bool)` |
| `deserialize: PartialFunction[(String, JObject), Any]` | `func(rt.Tuple2[string, *JObject]) (any, bool)` |
| `classOf[C]` | `NewClass(jvmName, constructor, paramNames...) *Class` |
| `write(a)(formats)` | `Write(a, formats, classes...) string` |
| `read[T](s)(formats)` | `Read[T](s, formats, classes...) T` |
| `MappingException(msg, cause)` | `NewMappingException(msg, cause) *MappingException` |

* Go has no reflection on constructors, so `Class` carries the constructor and its parameter names. `classes` describes case classes
  without type hint; reading any case class needs a descriptor.
* `Write` also accepts an `rt.Product` without descriptor. It then uses the names of the struct's own fields, in order.
* Type hints are written as first field `jsonClass`, with the class name after the last `.`, e.g. `errors$Internal`. A field with that
  name selects the class on reading: first `deserialize`, then the listed classes.
* Supported types: strings, booleans, `int`, `int64`, `*big.Int`, `float64`, `rt.Map` with string keys, slices, `any`, and case
  classes. `rt.Set` and `rt.Option` can only be written. A `None` field is left out.
* `Read` panics with `*ParseException` or `*MappingException`. Both are errors for `rt.TryCatch`.
  A value of the wrong class inside a collection gives `*rt.ClassCastException`; the JVM throws it at the first use of the element.
* The parser is as lenient as the original: commas are optional, input that ends before the outermost value is complete is `JNothing`,
  and unknown escapes become a backslash. Messages end with `Near: ` and the same 20 characters of context.

## Remaining differences

* Texts that show JVM classes: `Do not know how to convert .. into ..`, `No constructor for type ..` and `Parsed JSON values do not
  match ..` contain Go type names for non-primitive types, because the JVM names are not known in Go. The mapping in `Expected
  collection but got ..` omits the constructor list, which prints reflection objects.
* An abstract class without type hint in the JSON gives `No constructor for type ..`. For an abstract class (not a trait), lift-json
  fails with `Parsed JSON values do not match ..`; Go interfaces do not tell the two apart.
* `NewClass` fixes one constructor per class. lift-json picks the best match among all; the classes in use have one each.
* Map fields are written in the iteration order of `rt.Map`, which need not be that of Scala's `Map`. Reading does not depend on it.
* Lone surrogates in strings become U+FFFD, because Go strings are UTF-8.
* Causes of a `ParseException` carry Go's texts for bad numbers and hex digits. The `ParseException` message itself is the same.
* `UnexpectedNode.stackTrace` holds Go stack frames; lift-json inspects `java.lang.StackTraceElement` by reflection.
* Not provided, because ViperCache does not use it: dates, symbols, `Float`, `Short`, `Byte`, tuples, arrays, reading `Set` and `Option`,
  custom and field serializers, full type hints, pretty printing, merge, diff, XML, the DSL and the pull-parser interface.

Caller's note: for a missing node, `core_viper_cache.go` throws `No matching node found ..` itself. The Scala code returns a function there
by mistake, and lift-json reports `Parsed JSON values do not match with class constructor ..`. Reading fails in both cases.
